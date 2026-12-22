# PADDOCK GATE（Tauri の窓）の起動確認（GitHub Actions の Windows で）
#   起動・画面とのやりとり・常に最前面・開いた窓が前に出る・2回目の起動・窓を閉じても動く・終了・アップデートの入れ替え
#   -Prev：いま配っているバージョンの zip（会場の PC に入っているもの）。そこからこのバージョンへの入れ替えも確かめる
param([Parameter(Mandatory = $true)][string]$Zip, [string]$Out = "smoke", [string]$Prev = "", [string]$Ver = "")
$ErrorActionPreference = "Continue"
$fail = 0
function Bad($m) { Write-Host "::error::$m"; $script:fail = 1 }
function Ok($m) { Write-Host "OK $m" }

New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
$dst = Join-Path $env:RUNNER_TEMP "試験 用 フォルダ"   # 日本語・空白の入った場所でも動くか
Remove-Item -Recurse -Force $dst -ErrorAction SilentlyContinue
Expand-Archive $Zip $dst
$dir = Join-Path $dst "PADDOCK_GATE"
$exe = Join-Path $dir "PADDOCK_GATE.exe"
$rt = Join-Path $dir "runtime"

Add-Type -AssemblyName System.Windows.Forms, System.Drawing
Add-Type @"
using System; using System.Runtime.InteropServices; using System.Text;
public static class W {
  public delegate bool EnumProc(IntPtr h, IntPtr l);
  [DllImport("user32.dll")] public static extern bool EnumWindows(EnumProc f, IntPtr l);
  [DllImport("user32.dll")] public static extern uint GetWindowThreadProcessId(IntPtr h, out uint pid);
  [DllImport("user32.dll", CharSet=CharSet.Unicode)] public static extern int GetWindowText(IntPtr h, StringBuilder s, int n);
  [DllImport("user32.dll")] public static extern bool IsWindowVisible(IntPtr h);
  [DllImport("user32.dll")] public static extern IntPtr PostMessage(IntPtr h, uint m, IntPtr w, IntPtr l);
  [DllImport("user32.dll")] public static extern IntPtr GetWindowLongPtr(IntPtr h, int i);
  public static IntPtr Find(uint want) {
    IntPtr found = IntPtr.Zero;
    EnumWindows((h, l) => { uint pid; GetWindowThreadProcessId(h, out pid); var sb = new StringBuilder(256); GetWindowText(h, sb, 256);
      if (pid == want && sb.ToString().Contains("PADDOCK GATE")) { found = h; return false; } return true; }, IntPtr.Zero);
    return found;
  }
  public static bool Top(IntPtr h) { return ((long)GetWindowLongPtr(h, -20) & 0x8) != 0; }
  [StructLayout(LayoutKind.Sequential)] public struct RECT { public int L, T, R, B; }
  [StructLayout(LayoutKind.Sequential)] public struct PT { public int X, Y; }
  [DllImport("user32.dll")] public static extern bool GetWindowRect(IntPtr h, out RECT r);
  [DllImport("user32.dll")] public static extern IntPtr WindowFromPoint(PT p);
  [DllImport("user32.dll")] public static extern IntPtr GetAncestor(IntPtr h, uint f);
  // GATE の窓の真ん中に見えているのが、GATE 自身か
  public static bool Visible(IntPtr h, uint pid) {
    RECT r; if (!GetWindowRect(h, out r)) return false;
    PT p; p.X = (r.L + r.R) / 2; p.Y = (r.T + r.B) / 2;
    IntPtr w = GetAncestor(WindowFromPoint(p), 2); uint q; GetWindowThreadProcessId(w, out q); return q == pid;
  }
}
"@
function Shot($name) {
  try {
    $b = [System.Windows.Forms.Screen]::PrimaryScreen.Bounds
    $bmp = New-Object System.Drawing.Bitmap $b.Width, $b.Height
    $g = [System.Drawing.Graphics]::FromImage($bmp); $g.CopyFromScreen($b.Location, [System.Drawing.Point]::Empty, $b.Size)
    $bmp.Save((Join-Path $Out "$name.png")); $g.Dispose(); $bmp.Dispose()
  } catch { Write-Host "（画面を撮れませんでした: $_）" }
}
function Ping() {
  try { $r = Invoke-WebRequest -UseBasicParsing http://127.0.0.1:8797/api/ping -TimeoutSec 2; return $r.Content } catch { return "" }
}
function Count($n) { @(Get-Process -Name $n -ErrorAction SilentlyContinue).Count }

$env:PADDOCK_SELFTEST = "1"
Start-Process $exe | Out-Null
$v = ""
for ($i = 0; $i -lt 90 -and -not ($v -match "PADDOCK GATE"); $i++) { Start-Sleep 1; $v = Ping }
if ($v -match "PADDOCK GATE") { Ok "エンジンが応える $v" } else { Bad "エンジンが応えない" }

for ($i = 0; $i -lt 60 -and -not (Test-Path "$rt\selftest.txt"); $i++) { Start-Sleep 1 }
Shot "1-start"
if (Test-Path "$rt\selftest.txt") {
  $t = Get-Content "$rt\selftest.txt" -Raw; Write-Host $t
  if ($t -match "IPC_OK") { Ok "画面と窓がやりとりできる" } else { Bad "画面と窓がやりとりできない" }
  if ($t -match "TOPMOST_BEFORE=true") { Ok "常に最前面（既定）" } else { Bad "常に最前面になっていない" }
  if ($t -match "TOPMOST_DURING_OPEN=false") { Ok "開くときは最前面を外す" } else { Bad "開くときに最前面が外れない" }
  if ($t -match "FOREGROUND_IS_GATE=false") { Ok "開いた窓が前に出た" } else { Bad "開いた窓が前に出ない" }
  if ($t -match "TOPMOST_AFTER_RETURN=true") { Ok "GATE に戻ると最前面に戻る" } else { Bad "GATE に戻っても最前面に戻らない" }
} else { Bad "画面とのやりとりの試験結果が無い" }
Get-Process notepad -ErrorAction SilentlyContinue | Stop-Process -Force

# 2回目の起動：新しく増えない（開いている窓が前に出るだけ）
Start-Process $exe | Out-Null
Start-Sleep 6
if ((Count "PADDOCK_GATE") -eq 1) { Ok "2回目の起動で増えない" } else { Bad "2回目の起動で窓が増えた（$(Count 'PADDOCK_GATE')）" }
if ((Count "PADDOCK_GATE_core") -eq 1) { Ok "エンジンは1つ" } else { Bad "エンジンが $(Count 'PADDOCK_GATE_core') 個" }

# 同じ画面に全画面の窓（スライドショーなど）が出たら、最前面をやめる。消えたら戻す
$gp = (Get-Process -Name PADDOCK_GATE | Select-Object -First 1).Id
$h = [W]::Find([uint32]$gp)
if ($h -ne [IntPtr]::Zero) {
  $fs = Start-Process pwsh -PassThru -WindowStyle Hidden -ArgumentList "-NoProfile", "-Command", "Add-Type -AssemblyName System.Windows.Forms; `$f = New-Object System.Windows.Forms.Form; `$f.Text='架空の全画面'; `$f.FormBorderStyle='None'; `$f.WindowState='Maximized'; `$f.Show(); `$t=[DateTime]::Now; while(([DateTime]::Now-`$t).TotalSeconds -lt 18){ [System.Windows.Forms.Application]::DoEvents(); Start-Sleep -Milliseconds 50 }"
  # 全画面の窓が出るまで待つ（CI の PC が遅いときもあるので、最大 15 秒）
  for ($i = 0; $i -lt 30 -and [W]::Top($h); $i++) { Start-Sleep -Milliseconds 500 }
  Start-Sleep 1
  Shot "3-fullscreen"
  if (-not [W]::Top($h)) { Ok "全画面の窓があると最前面をやめる" } else { Bad "全画面の窓があっても最前面のまま" }
  if (-not [W]::Visible($h, [uint32]$gp)) { Ok "全画面の窓の後ろに回る" } else { Bad "全画面の窓の上に GATE が見えている" }
  $fs | Wait-Process -Timeout 20 -ErrorAction SilentlyContinue
  Start-Sleep 3
  if ([W]::Top($h)) { Ok "全画面の窓が消えると最前面に戻る" } else { Bad "全画面の窓が消えても最前面に戻らない" }
}

# 窓を閉じても動いている（タスクバーのアイコンから開ける）
if ($h -ne [IntPtr]::Zero) {
  [W]::PostMessage($h, 0x0010, [IntPtr]::Zero, [IntPtr]::Zero) | Out-Null   # WM_CLOSE
  Start-Sleep 3
  if (-not [W]::IsWindowVisible($h) -and (Count "PADDOCK_GATE") -eq 1 -and (Ping) -match "PADDOCK GATE") { Ok "窓を閉じても裏で動く" } else { Bad "窓を閉じたら止まった／隠れない" }
  Start-Process $exe | Out-Null   # もう一度起動 → 窓が出る
  Start-Sleep 4
  if ([W]::IsWindowVisible($h)) { Ok "もう一度起動すると窓が出る" } else { Bad "もう一度起動しても窓が出ない" }
  Shot "2-reopen"
} else { Bad "PADDOCK GATE の窓が見つからない" }

# 終了（タスクバーのアイコンの［終了］と同じ頼み方）
$key = (Get-Content "$rt\shell.key" -Raw).Trim()
try { Invoke-WebRequest -UseBasicParsing -Method POST -Headers @{ "X-SW-Shell" = $key } -ContentType "application/json" -Body "{}" http://127.0.0.1:8797/api/shell/quit | Out-Null } catch { Bad "終了を頼めない: $_" }
for ($i = 0; $i -lt 30 -and ((Count "PADDOCK_GATE") + (Count "PADDOCK_GATE_core")) -gt 0; $i++) { Start-Sleep 1 }
if (((Count "PADDOCK_GATE") + (Count "PADDOCK_GATE_core")) -eq 0) { Ok "終了した" } else { Bad "終了しない" }

Copy-Item "$rt\shell.log", "$rt\last_run.log", "$rt\selftest.txt" $Out -ErrorAction SilentlyContinue

# アップデートの入れ替え：エンジンが用意したもの（runtime_update）を、次の起動で入れ替えて起動し直す
$env:PADDOCK_SELFTEST = ""
$up = Join-Path $dir "runtime_update"
function WaitUi($n) {   # 窓と画面がつながるまで待つ（起動の途中で終了を頼むと、窓がエンジンを待ち続けて runtime をつかんだままになる）
  for ($i = 0; $i -lt 60; $i++) { if (([regex]::Matches((Get-Content "$rt\shell.log" -Raw -Encoding utf8 -ErrorAction SilentlyContinue), "画面とつながりました")).Count -ge $n) { return }; Start-Sleep 1 }
  Write-Host "（窓と画面がつながったのを確かめられません）"
}
function Connected {   # いちばん新しい起動のあとに、窓と画面がつながったか
  $t = "" + (Get-Content "$rt\shell.log" -Raw -Encoding utf8 -ErrorAction SilentlyContinue)
  return $t.LastIndexOf("画面とつながりました", [StringComparison]::Ordinal) -gt $t.LastIndexOf("起動（ポート", [StringComparison]::Ordinal)
}
function Stage($mark) {   # エンジンが用意したのと同じ置き方をする
  $tmp = Join-Path $env:RUNNER_TEMP "upd_src"
  Remove-Item -Recurse -Force $tmp, $up -ErrorAction SilentlyContinue
  Expand-Archive $Zip $tmp
  New-Item -ItemType Directory -Force $up | Out-Null
  Move-Item (Join-Path $tmp "PADDOCK_GATE") (Join-Path $up "files")
  Set-Content (Join-Path $up "files\runtime\app\$mark") "架空の新しいバージョン"
  Set-Content (Join-Path $up "ready.json") '{"version": "999.0.0"}'
}
function Quit($when) {
  $key = (Get-Content "$rt\shell.key" -Raw).Trim()
  try { Invoke-WebRequest -UseBasicParsing -Method POST -Headers @{ "X-SW-Shell" = $key } -ContentType "application/json" -Body "{}" http://127.0.0.1:8797/api/shell/quit | Out-Null } catch { Bad "終了を頼めない（$when）: $_" }
  for ($i = 0; $i -lt 30 -and ((Count "PADDOCK_GATE") + (Count "PADDOCK_GATE_core")) -gt 0; $i++) { Start-Sleep 1 }
  if (((Count "PADDOCK_GATE") + (Count "PADDOCK_GATE_core")) -gt 0) { Bad "終わらない（$when）" }
}
Stage "UPDATED.txt"
$dataBefore = Get-ChildItem $dir -Directory | Where-Object { $_.Name -like "*_data" } | ForEach-Object { $_.Name }
Start-Process $exe | Out-Null
$v = ""
for ($i = 0; $i -lt 90 -and -not ($v -match "PADDOCK GATE"); $i++) { Start-Sleep 1; $v = Ping }
if ($v -match "PADDOCK GATE") { Ok "入れ替えて起動し直した $v" } else { Bad "アップデートのあと起動しない" }
if (Test-Path (Join-Path $rt "app\UPDATED.txt")) { Ok "runtime が新しいものに入れ替わった" } else { Bad "runtime が入れ替わっていない" }
# 画面まで出たのを確かめてから、前のものを片付ける
for ($i = 0; $i -lt 60 -and ((Test-Path (Join-Path $dir "PADDOCK_GATE.exe.prev")) -or (Test-Path (Join-Path $dir "runtime_prev"))); $i++) { Start-Sleep 1 }
if (-not (Test-Path (Join-Path $dir "PADDOCK_GATE.exe.prev")) -and -not (Test-Path (Join-Path $dir "runtime_prev"))) { Ok "動いたのを確かめて、前の exe・runtime を片付けた（$i 秒）" } else { Bad "前の exe・runtime が残っている" }
if (-not (Test-Path $up)) { Ok "用意したものを片付けた" } else { Bad "runtime_update が残っている" }
if (Test-Path (Join-Path $rt "shell.json")) { Ok "最前面の設定を引き継いだ" } else { Write-Host "（shell.json は元から無し）" }
$dataAfter = Get-ChildItem $dir -Directory | Where-Object { $_.Name -like "*_data" } | ForEach-Object { $_.Name }
if ("$dataBefore" -eq "$dataAfter" -and "$dataAfter") { Ok "設定・記録のフォルダはそのまま（$dataAfter）" } else { Bad "設定・記録のフォルダが変わった（$dataBefore → $dataAfter）" }
if ((Get-Content "$rt\shell.log" -Raw) -match "\[update\].*入れ替えました") { Ok "入れ替えの記録がある" } else { Bad "入れ替えの記録が無い" }
if ((Count "PADDOCK_GATE") -eq 1) { Ok "入れ替えのあとも窓は1つ" } else { Bad "入れ替えのあと窓が $(Count 'PADDOCK_GATE') 個" }
Quit "入れ替えのあと"
Copy-Item "$rt\shell.log" (Join-Path $Out "shell_after_update.log") -ErrorAction SilentlyContinue

# 動かない新しいバージョンに入れ替わったとき：前のバージョンに自動で戻る
Stage "BROKEN.txt"
Set-Content (Join-Path $up "files\runtime\app\sw_nas_operator.pyc") "こわれたファイル"
Start-Process $exe | Out-Null
$v = ""
for ($i = 0; $i -lt 150 -and -not ($v -match "PADDOCK GATE"); $i++) { Start-Sleep 1; $v = Ping }
if ($v -match "PADDOCK GATE") { Ok "動かないバージョンから戻って起動した（$i 秒）" } else { Bad "動かないバージョンに入れ替わったまま起動しない" }
if ((Test-Path (Join-Path $rt "app\UPDATED.txt")) -and -not (Test-Path (Join-Path $rt "app\BROKEN.txt"))) { Ok "runtime が前のものに戻った" } else { Bad "runtime が前のものに戻っていない" }
if ((Get-Content "$rt\update_failed.txt" -Raw -Encoding utf8 -ErrorAction SilentlyContinue) -match "前のバージョンに戻しました") { Ok "戻した理由の記録がある" } else { Bad "戻した理由の記録が無い" }
if (Test-Path "$rt\update_skip.json") { Ok "同じバージョンを自動で入れ直さない" } else { Bad "update_skip.json が無い" }
if ((Count "PADDOCK_GATE") -eq 1) { Ok "戻したあとも窓は1つ" } else { Bad "戻したあと窓が $(Count 'PADDOCK_GATE') 個" }
for ($i = 0; $i -lt 60 -and -not (Connected); $i++) { Start-Sleep 1 }
if (Connected) { Ok "戻したあと、窓に画面が出た" } else { Bad "戻したあと、窓に画面が出ない" }
Start-Sleep 2      # 描き終わってから撮る
Shot "4-rollback"
Quit "戻したあと"
Copy-Item "$rt\shell.log" (Join-Path $Out "shell_after_rollback.log") -ErrorAction SilentlyContinue

# いま配っているバージョンから、このバージョンへ（会場の PC で実際に起きる入れ替え。入れ替えるのは前のバージョンの exe）
if ($Prev) {
  $dst = Join-Path $env:RUNNER_TEMP "配布中のバージョン"
  Remove-Item -Recurse -Force $dst -ErrorAction SilentlyContinue
  Expand-Archive $Prev $dst
  $dir = Join-Path $dst "PADDOCK_GATE"; $exe = Join-Path $dir "PADDOCK_GATE.exe"; $rt = Join-Path $dir "runtime"; $up = Join-Path $dir "runtime_update"
  New-Item -ItemType Directory -Force (Join-Path $dir "sw_nas_operator_data") | Out-Null
  Set-Content (Join-Path $dir "sw_nas_operator_data\update.json") '{"auto": false}'     # 本物のアップデートと重ならないように
  Set-Content (Join-Path $dir "sw_nas_operator_data\open_settings.json") '{"enabled": true, "dbl": "show", "multi": "folder"}' # 架空の設定（引き継がれるか）
  Start-Process $exe | Out-Null
  $v = ""
  for ($i = 0; $i -lt 90 -and -not ($v -match "PADDOCK GATE"); $i++) { Start-Sleep 1; $v = Ping }
  Write-Host "配布中のバージョン: $v"
  WaitUi 1
  Quit "配布中のバージョン"
  Stage "FROM_RELEASE.txt"
  Start-Process $exe | Out-Null
  $v = ""
  for ($i = 0; $i -lt 120 -and -not ($v -match [regex]::Escape("`"$Ver`"")); $i++) { Start-Sleep 1; $v = Ping }
  if ($v -match [regex]::Escape("`"$Ver`"")) { Ok "配布中のバージョンから入れ替わった $v（$i 秒）" } else { Bad "配布中のバージョンから入れ替わらない（$v）" }
  for ($i = 0; $i -lt 60 -and ((Test-Path "$exe.prev") -or (Test-Path (Join-Path $dir "runtime_prev"))); $i++) { Start-Sleep 1 }
  if (-not (Test-Path "$exe.prev") -and -not (Test-Path (Join-Path $dir "runtime_prev"))) { Ok "画面が出たのを確かめて片付けた（$i 秒）" } else { Bad "前の exe・runtime が残っている" }
  if ((Get-Content (Join-Path $dir "sw_nas_operator_data\open_settings.json") -Raw) -match '"multi":\s*"folder"') { Ok "設定を引き継いだ" } else { Bad "設定が変わった" }
  if ((Count "PADDOCK_GATE") -eq 1) { Ok "窓は1つ" } else { Bad "窓が $(Count 'PADDOCK_GATE') 個" }
  WaitUi 2
  Shot "5-from-release"
  Quit "配布中のバージョンからの入れ替えのあと"
  Copy-Item "$rt\shell.log" (Join-Path $Out "shell_from_release.log") -ErrorAction SilentlyContinue
}
exit $fail
