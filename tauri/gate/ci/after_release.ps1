# リリースを出したあとの確認（GitHub Actions の Windows で）
#   1つ前のリリースの PADDOCK GATE を起動し、GitHub から新しいバージョンを取ってきて、［終了して入れ替える］で入れ替わるかを確かめる
param([Parameter(Mandatory = $true)][string]$Prev, [Parameter(Mandatory = $true)][string]$Ver, [string]$Out = "after")
$ErrorActionPreference = "Continue"
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
$dst = Join-Path $env:RUNNER_TEMP "前のリリース"
Expand-Archive $Prev $dst
$dir = Join-Path $dst "PADDOCK_GATE"
$base = "http://127.0.0.1:8797"
function Ver() { try { return (Invoke-RestMethod "$base/api/ping" -TimeoutSec 2).version } catch { return "" } }
function Api($path, $body) {
  $page = (Invoke-WebRequest -UseBasicParsing "$base/").Content
  $token = [regex]::Match($page, '"?token"?:\s*"([^"]+)"').Groups[1].Value
  $h = @{ "X-SW-Token" = $token }
  if ($null -eq $body) { return Invoke-RestMethod "$base$path" -Headers $h }
  return Invoke-RestMethod "$base$path" -Method POST -Headers $h -ContentType "application/json" -Body $body
}
function End($code) {
  Copy-Item "$dir\runtime\shell.log", "$dir\runtime\last_run.log" $Out -ErrorAction SilentlyContinue
  Get-Process PADDOCK_GATE, PADDOCK_GATE_core -ErrorAction SilentlyContinue | Stop-Process -Force
  exit $code
}
Start-Process (Join-Path $dir "PADDOCK_GATE.exe") | Out-Null
$v = ""
for ($i = 0; $i -lt 90 -and -not $v; $i++) { Start-Sleep 1; $v = Ver }
Write-Host "起動したバージョン: $v"
if (-not $v -or $v -eq $Ver) { Write-Host "::error::前のリリースが起動しない（$v）"; End 1 }
for ($i = 0; $i -lt 60 -and -not ((Get-Content "$dir\runtime\shell.log" -Raw -Encoding utf8 -ErrorAction SilentlyContinue) -match "画面とつながりました"); $i++) { Start-Sleep 1 }
$u = $null
$i = 0
foreach ($try in 1..5) {      # 出したばかりのリリースが、GitHub の一覧に出るまで少しかかることがある
  Api "/api/op/update" '{"check": true}' | Out-Null
  for ($k = 0; $k -lt 180; $k++) { Start-Sleep 1; $i++; $u = Api "/api/op/update"; if ($k -ge 3 -and $u.state -in "ready", "error", "latest") { break } }
  Write-Host "$try 回目: state=$($u.state) ready=$($u.ready) latest=$($u.latest) $($u.msg)"
  if ($u.state -eq "ready" -and $u.ready -eq $Ver) { break }
  Start-Sleep 30
}
if ($u.state -ne "ready" -or $u.ready -ne $Ver) { Write-Host "::error::新しいバージョンを用意できない（$($u.state) $($u.msg)）"; End 1 }
Write-Host "OK GitHub から v$Ver を取ってきて用意した（$i 秒）"
Api "/api/op/update/apply" "{}" | Out-Null
$v = ""
for ($i = 0; $i -lt 120 -and $v -ne $Ver; $i++) { Start-Sleep 1; $v = Ver }
if ($v -ne $Ver) { Write-Host "::error::［終了して入れ替える］で入れ替わらない（$v）"; End 1 }
Write-Host "OK ［終了して入れ替える］で v$Ver に入れ替わって起動した（$i 秒）"
End 0
