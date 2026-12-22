# PADDOCK SCOUT・SADDLE（Windows）の起動確認（GitHub Actions の Windows で）
#   配布 zip を展開して exe を起動 → 応える・黒い画面が出ない・設定がexeの横にできる → 2回目の起動で増えない → 終了
param([string]$Dist = "dist", [string]$Out = "smoke")
$ErrorActionPreference = "Continue"
$fail = 0
function Bad($m) { Write-Host "::error::$m"; $script:fail = 1 }
function Ok($m) { Write-Host "OK $m" }
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
Add-Type -AssemblyName System.Windows.Forms, System.Drawing
function Shot($name) {
  try {
    $b = [System.Windows.Forms.Screen]::PrimaryScreen.Bounds
    $bmp = New-Object System.Drawing.Bitmap $b.Width, $b.Height
    $g = [System.Drawing.Graphics]::FromImage($bmp); $g.CopyFromScreen($b.Location, [System.Drawing.Point]::Empty, $b.Size)
    $bmp.Save((Join-Path $Out "$name.png")); $g.Dispose(); $bmp.Dispose()
  } catch { Write-Host "（画面を撮れませんでした: $_）" }
}
function Count($n) { @(Get-Process -Name $n -ErrorAction SilentlyContinue).Count }

foreach ($a in @(@{ n = "PADDOCK_SCOUT"; t = "PADDOCK SCOUT"; port = 8790; src = "sw_nas_watch.py" }, @{ n = "PADDOCK_SADDLE"; t = "PADDOCK SADDLE"; port = 8795; src = "sw_nas_reception.py" })) {
  $ver = [regex]::Match((Get-Content $a.src -Raw -Encoding utf8), '(?m)^VERSION = "([^"]+)"').Groups[1].Value
  $zip = Join-Path $Dist "$($a.n)_v${ver}_Windows.zip"
  if (-not (Test-Path $zip)) { Bad "$zip が無い"; continue }
  $dst = Join-Path $env:RUNNER_TEMP "試験 用 フォルダ"       # 日本語・空白の入った場所でも動くか
  Remove-Item -Recurse -Force $dst -ErrorAction SilentlyContinue
  Expand-Archive $zip $dst
  $dir = Join-Path $dst $a.n; $exe = Join-Path $dir "$($a.n).exe"; $base = "http://127.0.0.1:$($a.port)"
  # 架空の NAS（このPCの共有フォルダ）を見せる
  $nas = Join-Path $env:RUNNER_TEMP "nas_$($a.n)"
  New-Item -ItemType Directory -Force "$nas\架空学会\第1会場\S01 0900-1000 架空セッション\001_架空A" | Out-Null
  Set-Content "$nas\架空学会\第1会場\S01 0900-1000 架空セッション\001_架空A\発表.pdf" "架空"
  $share = "nas$($a.port)"
  New-SmbShare -Name $share -Path $nas -FullAccess Everyone | Out-Null
  Start-Process $exe -ArgumentList "--root", "\\localhost\$share\架空学会", "--depth", "3" | Out-Null
  $p = $null
  for ($i = 0; $i -lt 90 -and -not $p; $i++) { Start-Sleep 1; try { $p = Invoke-RestMethod "$base/api/ping" -TimeoutSec 2 } catch { } }
  if ($p.app -eq $a.t -and $p.version -eq $ver) { Ok "$($a.t) v$ver が起動した（$i 秒）" } else { Bad "$($a.t) が起動しない（$($p | ConvertTo-Json -Compress)）"; continue }
  $page = (Invoke-WebRequest -UseBasicParsing "$base/").Content
  $token = [regex]::Match($page, '"?token"?:\s*"([^"]+)"').Groups[1].Value
  $h = @{ "X-SW-Token" = $token }
  $n = 0
  for ($i = 0; $i -lt 60 -and $n -lt 1; $i++) { Start-Sleep 1; try { $n = @((Invoke-RestMethod "$base/api/state" -Headers $h).roots[0].groups | Where-Object { $_.key -like "*001_架空A" }).Count } catch { } }
  if ($n -eq 1) { Ok "共有フォルダの演者を読めた" } else { Bad "共有フォルダの演者を読めない" }
  $win = $null                                             # 画面（Chrome / Edge のアプリの窓）が出たか
  for ($i = 0; $i -lt 60 -and -not $win; $i++) { Start-Sleep 1; $win = Get-Process | Where-Object { $_.MainWindowTitle -like "*$($a.t)*" } | Select-Object -First 1 }
  if ($win) { Ok "画面の窓が出た（$($win.ProcessName)、$i 秒）" } else { Bad "画面の窓が出ない" }
  Start-Sleep 3
  Shot $a.n
  if (@(Get-Process | Where-Object { $_.ProcessName -like "$($a.n)*" -and $_.MainWindowTitle -match "cmd|python|core" }).Count -eq 0) { Ok "黒い画面が出ない" } else { Bad "黒い画面が出ている" }
  if (Get-ChildItem $dir -Directory | Where-Object { $_.Name -like "*_data" }) { Ok "設定・記録は exe の横" } else { Bad "設定・記録のフォルダが無い" }
  Start-Process $exe | Out-Null
  Start-Sleep 6
  if ((Count "$($a.n)_core") -eq 1) { Ok "2回目の起動で増えない" } else { Bad "2回目の起動で増えた（$(Count "$($a.n)_core")）" }
  try { Invoke-RestMethod "$base/api/quit" -Method POST -Headers $h -ContentType "application/json" -Body "{}" | Out-Null } catch { Bad "終了を頼めない: $_" }
  for ($i = 0; $i -lt 30 -and ((Count $a.n) + (Count "$($a.n)_core")) -gt 0; $i++) { Start-Sleep 1 }
  if (((Count $a.n) + (Count "$($a.n)_core")) -eq 0) { Ok "終了した" } else { Bad "終了しない" }
  Copy-Item "$dir\runtime\last_run.log" (Join-Path $Out "$($a.n).log") -ErrorAction SilentlyContinue
  Remove-SmbShare -Name $share -Force
}
exit $fail
