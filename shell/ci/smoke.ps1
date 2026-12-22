# 3つのアプリの起動確認（GitHub Actions の Windows で）
#   共通：起動・画面が出るまでの時間・2回目の起動・閉じる・終了・アップデートの入れ替えと戻し・いま配っているバージョンからの入れ替え・Windows の終了
#   GATE：常に最前面・開いたウィンドウが前に出る・発表順のドラッグ ／ SCOUT：通知・閉じたら終わる ／ SADDLE：ファイルのドロップ
#   -Prev：いま配っているバージョンの zip（会場の PC に入っているもの）
param([Parameter(Mandatory = $true)][ValidateSet("GATE", "SCOUT", "SADDLE")][string]$Kind, [Parameter(Mandatory = $true)][string]$Zip,
  [Parameter(Mandatory = $true)][string]$Ver, [string]$Out = "smoke", [string]$Prev = "")
. "$PSScriptRoot/lib.ps1"
$App = $Apps[$Kind]; $Name = "PADDOCK_$Kind"; $Base = "http://127.0.0.1:$($App.port)"
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
$Zip = (Resolve-Path $Zip).Path
$temp = $env:RUNNER_TEMP

# ---------------- 架空の NAS（このPCの共有フォルダ）
$ses = "$temp\nas\架空学会\第1会場\S01 0900-1000 架空セッション"
foreach ($n in "001_架空 一郎", "002_架空 二郎", "003_架空 三郎") { New-Item -ItemType Directory -Force "$ses\$n" | Out-Null; Set-Content "$ses\$n\発表.pdf" "架空のデータ" }
New-SmbShare -Name "nas" -Path "$temp\nas" -FullAccess Everyone | Out-Null
$root = "\\localhost\nas\架空学会"

# ---------------- 展開（日本語・空白の入った場所でも動くか）
Expand-Archive $Zip "$temp\試験 用 フォルダ"
Place "$temp\試験 用 フォルダ"
$arg = "--root `"$root`" --depth 3"
function Config($d) {   # GATE は、会場とコピー先を設定したところから始める
  New-Item -ItemType Directory -Force (Join-Path $d $App.data) | Out-Null
  $c = @{ roots = @(@{ id = "r00000001"; path = $root; label = "架空学会"; depth = 3; enabled = $true }); poll_sec = 1; settle_sec = 0
    op = @{ enabled = $true; root = "r00000001"; venue = "第1会場"; dests = @(@{ id = "d00000001"; path = "$temp\講演資料"; enabled = $true; label = "このPC" }) } }
  Set-Content (Join-Path $d "$($App.data)\config.json") ($c | ConvertTo-Json -Depth 6) -Encoding utf8
}
if ($Kind -eq "GATE") { Config $dir; $arg = $null }
function MyPid() { return [uint32](Get-Process -Name $Name | Select-Object -First 1).Id }
function Close-Win() { [W]::PostMessage($h, 0x0010, [IntPtr]::Zero, [IntPtr]::Zero) | Out-Null }   # WM_CLOSE

# ---------------- 起動
if ($Kind -eq "GATE") { $env:PADDOCK_SELFTEST = "1" }
Launch $arg
$p = WaitPing 90
if ($p -and $p.version -eq $Ver) { Ok "エンジンが応える（v$($p.version)）" } else { Bad "エンジンが応えない（$($p | ConvertTo-Json -Compress)）" }
if (WaitUi 90) { Ok "画面が出た：展開した直後の1回目 $(UiSec) 秒" } else { Bad "画面が出ない" }
$h = [W]::Find((MyPid), $App.title)
if ($h -ne [IntPtr]::Zero -and [W]::IsWindowVisible($h)) { Ok "ウィンドウが出た（$([W]::Text($h))）" } else { Bad "ウィンドウが見つからない" }
(ShellLog) -split "`n" | ForEach-Object { Write-Host "    $_" }

if ($Kind -eq "GATE") {   # 常に最前面（exe の中の試験）
  Until 60 { Test-Path "$rt\selftest.txt" } | Out-Null
  $env:PADDOCK_SELFTEST = ""
  $t = "" + (Get-Content "$rt\selftest.txt" -Raw -ErrorAction SilentlyContinue); Write-Host $t
  if ($t -match "TOPMOST_BEFORE=true") { Ok "常に最前面（既定）" } else { Bad "常に最前面になっていない" }
  if ($t -match "TOPMOST_DURING_OPEN=false") { Ok "開くときは最前面を外す" } else { Bad "開くときに最前面が外れない" }
  if ($t -match "FOREGROUND_IS_GATE=false") { Ok "開いたウィンドウが前に出た" } else { Bad "開いたウィンドウが前に出ない" }
  if ($t -match "TOPMOST_AFTER_RETURN=true") { Ok "GATE に戻ると最前面に戻る" } else { Bad "GATE に戻っても最前面に戻らない" }
  Get-Process notepad -ErrorAction SilentlyContinue | Stop-Process -Force
}
if (Until 60 { @((Api "/api/state").roots[0].groups).Count -eq 3 }) { Ok "共有フォルダの演者を読めた" } else { Bad "共有フォルダの演者を読めない" }
if ($Kind -eq "GATE") {
  if (Until 40 { @(Get-ChildItem "$temp\講演資料" -Recurse -Filter 発表.pdf -ErrorAction SilentlyContinue).Count -eq 3 }) { Ok "コピー先へコピーした" } else { Bad "コピー先へコピーされない" }
}
Start-Sleep 2
Shot "1-start"
if (@(Get-Process | Where-Object { $_.ProcessName -like "$Name*" -and $_.MainWindowTitle -match "cmd|python|core" }).Count -eq 0) { Ok "黒い画面が出ない" } else { Bad "黒い画面が出ている" }
if (Test-Path (Join-Path $dir "$($App.data)\config.json")) { Ok "設定・記録は exe の横" } else { Bad "設定・記録のフォルダが無い" }
if ($Kind -ne "GATE") {
  if ((Test-Path (Join-Path $dir "$($App.data)\webview")) -and -not (Test-Path "$env:LOCALAPPDATA\com.seventhwell.paddock.$($Kind.ToLower())")) { Ok "画面の記録もフォルダの中だけ" } else { Bad "画面の記録がフォルダの外にある" }
}

# ---------------- 2回目の起動：新しく増えない（開いているウィンドウが前に出るだけ）
Start-Process $exe | Out-Null
Start-Sleep 5
if ((Count $Name) -eq 1 -and (Count "${Name}_core") -eq 1) { Ok "2回目の起動で増えない" } else { Bad "2回目の起動で増えた（$(Count $Name)・$(Count "${Name}_core")）" }

# ---------------- マウスでの操作（画面の部品の場所は、読み上げ用の情報から取る）
function El($text, $sec = 20) {   # いくつもあれば、いちばん左のもの（一覧の行）
  return Until $sec {
    $all = [System.Windows.Automation.AutomationElement]::FromHandle($h).FindAll([System.Windows.Automation.TreeScope]::Descendants, [System.Windows.Automation.Condition]::TrueCondition)
    $all | ForEach-Object { try { if ($_.Current.Name -eq $text -and $_.Current.BoundingRectangle.Width -gt 0) { $_.Current.BoundingRectangle } } catch { } } | Sort-Object X | Select-Object -First 1
  }
}
function Move-To($x, $y) { [W]::SetCursorPos([int]$x, [int]$y) | Out-Null; Start-Sleep -Milliseconds 40 }
function Drag($x1, $y1, $x2, $y2) {
  Move-To $x1 $y1; Start-Sleep -Milliseconds 200; [W]::Down(); Start-Sleep -Milliseconds 200
  foreach ($k in 1..25) { Move-To ($x1 + ($x2 - $x1) * $k / 25) ($y1 + ($y2 - $y1) * $k / 25) }
  Start-Sleep -Milliseconds 400; [W]::Up(); Start-Sleep 1
}
function Click($x, $y) { Move-To $x $y; [W]::Down(); Start-Sleep -Milliseconds 60; [W]::Up(); Start-Sleep 1 }
function Order() {   # いまの発表順（上から）
  $y = @{}; foreach ($n in "架空 一郎", "架空 二郎", "架空 三郎") { $r = El $n; if ($r) { $y[$n] = $r } }
  return @($y.GetEnumerator() | Sort-Object { $_.Value.Y })
}
function TryReorder() {   # いちばん上の演者を、いちばん下へドラッグ → 並びが変わったか（並びは PC に残るので、いまの並びを見てから動かす）
  $o = Order
  if ($o.Count -ne 3) { Write-Host "（演者の行が見つからない）"; return $false }
  $a = $o[0].Value; $c = $o[2].Value; $want = "$($o[1].Key)・$($o[2].Key)・$($o[0].Key)"
  Drag ($a.X + $a.Width / 2) ($a.Y + $a.Height / 2) ($c.X + $c.Width / 2) ($c.Y + $c.Height + 6)
  $now = ((Order) | ForEach-Object Key) -join "・"
  Write-Host "    前：$(($o | ForEach-Object Key) -join "・") → 後：$now"
  return $now -eq $want
}

if ($Kind -eq "GATE") {
  if (TryReorder) { Ok "発表順をドラッグで変えられる" } else { Bad "発表順をドラッグで変えられない" }
  Shot "2-reorder"
  # 同じ画面に全画面のウィンドウ（スライドショーなど）が出たら、最前面をやめる。消えたら戻す
  $fs = Start-Process pwsh -PassThru -WindowStyle Hidden -ArgumentList "-NoProfile", "-Command", "Add-Type -AssemblyName System.Windows.Forms; `$f = New-Object System.Windows.Forms.Form; `$f.Text='架空の全画面'; `$f.FormBorderStyle='None'; `$f.WindowState='Maximized'; `$f.Show(); `$t=[DateTime]::Now; while(([DateTime]::Now-`$t).TotalSeconds -lt 18){ [System.Windows.Forms.Application]::DoEvents(); Start-Sleep -Milliseconds 50 }"
  Until 15 { -not [W]::Top($h) } | Out-Null      # 出るまで待つ（CI の PC が遅いときもある）
  Start-Sleep 1
  Shot "3-fullscreen"
  if (-not [W]::Top($h)) { Ok "全画面のウィンドウがあると最前面をやめる" } else { Bad "全画面のウィンドウがあっても最前面のまま" }
  if (-not [W]::Visible($h, (MyPid))) { Ok "全画面のウィンドウの後ろに回る" } else { Bad "全画面のウィンドウの上に GATE が見えている" }
  $fs | Wait-Process -Timeout 20 -ErrorAction SilentlyContinue
  if (Until 5 { [W]::Top($h) }) { Ok "全画面のウィンドウが消えると最前面に戻る" } else { Bad "全画面のウィンドウが消えても最前面に戻らない" }
}

if ($Kind -eq "SCOUT") {   # 通知：最小化していても、新しいファイルが届いたら知らせる。クリックすると、SCOUT が前に出てその演者を開く
  [W]::ShowWindow($h, 6) | Out-Null
  Start-Sleep 3
  Set-Content "$ses\002_架空 二郎\差し替え.pdf" "架空のデータ その2"
  if (Until 20 { [W]::Popup() }) { Ok "最小化していても通知が出た" } else { Bad "通知が出ない" }
  Start-Sleep 1
  Shot "2-notify"
  $q = [W]::Popup()
  if ($q) { Click ($q[0] + 60) ($q[1] + 60) }
  if (Until 5 { [W]::GetForegroundWindow() -eq $h }) { Ok "通知をクリックすると、SCOUT が前に出る" } else { Bad "通知をクリックしても、SCOUT が前に出ない" }
  if (El "差し替え.pdf" 10) { Ok "通知の演者を開いた" } else { Bad "通知の演者が開かない" }
  Shot "3-notify-click"
}

if ($Kind -eq "SADDLE") {   # ほかのアプリからファイルをドロップ → 受け取る
  Set-Content "$temp\差し替え.pdf" "架空のデータ その2"
  [W]::SetWindowPos($h, [IntPtr](-1), 220, 0, 800, 720, 0) | Out-Null      # ほかのウィンドウに隠れないように、試験のあいだだけ最前面
  Start-Sleep 2
  $r = El "002_架空 二郎"
  if ($r) { Click ($r.X + $r.Width / 2) ($r.Y + $r.Height / 2) } else { Bad "演者の行が見つからない" }
  $src = Start-Process pwsh -PassThru -WindowStyle Hidden -ArgumentList "-NoProfile", "-Command", "Add-Type -AssemblyName System.Windows.Forms; `$f = New-Object System.Windows.Forms.Form; `$f.Text='架空のエクスプローラー'; `$f.StartPosition='Manual'; `$f.SetBounds(0,300,210,160); `$f.TopMost=`$true; `$d = New-Object System.Windows.Forms.DataObject; `$c = New-Object System.Collections.Specialized.StringCollection; [void]`$c.Add('$temp\差し替え.pdf'); `$d.SetFileDropList(`$c); `$f.Add_MouseDown({ [void]`$f.DoDragDrop(`$d, 'Copy') }); `$f.Show(); `$f.Hide(); `$f.Show(); [System.Windows.Forms.Application]::Run(`$f)"
  if (Until 15 { [W]::IsWindowVisible([W]::Find([uint32]$src.Id, "架空のエクスプローラー")) }) { Start-Sleep 1 } else { Bad "ドラッグ元のウィンドウが出ない" }
  $z = El "ここにファイル・フォルダをドロップ"
  if ($z) { Drag 100 400 ($z.X + $z.Width / 2) ($z.Y + $z.Height / 2) } else { Bad "ドロップする場所が見つからない" }
  $q = "root=$((Api "/api/state").roots[0].id)&group=$([uri]::EscapeDataString("第1会場/S01 0900-1000 架空セッション/002_架空 二郎"))"
  if (Until 20 { ((Api "/api/rx/tray?$q") | ConvertTo-Json -Depth 6 -Compress) -match "差し替え" }) { Ok "ドロップしたファイルを受け取った" } else { Bad "ドロップしたファイルを受け取れない" }
  Start-Sleep 1
  Shot "2-drop"
  $src | Stop-Process -Force -ErrorAction SilentlyContinue
  [W]::SetWindowPos($h, [IntPtr](-2), 0, 0, 0, 0, 3) | Out-Null
}

# ---------------- 閉じる
Close-Win
Start-Sleep 3
if (-not [W]::IsWindowVisible($h) -and (Alive) -eq 2 -and (Ping)) { Ok "閉じるとウィンドウが隠れ、裏で動いている" } else { Bad "閉じたときの動きがおかしい（$(Alive)）" }
Start-Process $exe | Out-Null
if ((Until 10 { [W]::IsWindowVisible($h) }) -and (Alive) -eq 2) { Ok "もう一度起動するとウィンドウが出る" } else { Bad "もう一度起動してもウィンドウが出ない" }
if (Until 20 { (Ping).clients -ge 1 }) { Ok "画面とつながっている" } else { Bad "画面とつながらない" }
Start-Sleep 2
Shot "4-reopen"
if ($Kind -eq "SCOUT") {
  Close-Win
  $t1 = Get-Date
  if (WaitEnd 70) { Ok "閉じたままにすると終わる（$([int]((Get-Date) - $t1).TotalSeconds) 秒）" } else { Bad "閉じたままにしても終わらない" }
  Launch $arg
  if (WaitUi) { Ok "起動し直した" } else { Bad "起動し直せない" }
  # exe が強制終了されたら、エンジンも残らない
  Get-Process -Name $Name | Stop-Process -Force
  if (WaitEnd 10) { Ok "強制終了すると、エンジンも終わる" } else { Bad "強制終了したあとにエンジンが残る" }
  Launch $arg
  if (WaitUi) { Ok "強制終了のあとも起動できる" } else { Bad "強制終了のあと起動できない" }
}
Quit "アイコンの［終了］"

# ---------------- 起動にかかる時間（2回目以降）
Launch $arg
if (WaitUi) {
  $s = UiSec
  if ($s -le 3) { Ok "起動から画面が出るまで $s 秒（目標 3 秒以内）" } else { Write-Host "::warning::$Kind の起動から画面が出るまで $s 秒（目標 3 秒以内）" }
} else { Bad "画面が出ない（2回目以降の起動）" }
Quit "起動時間を測ったあと"
Copy-Item "$rt\shell.log", "$rt\last_run.log", "$rt\selftest.txt" $Out -ErrorAction SilentlyContinue

# ---------------- アップデートの入れ替え：エンジンが用意したもの（runtime_update）を、次の起動で入れ替えて起動し直す
function Stage($mark) {   # エンジンが用意したのと同じ置き方をする
  Remove-Item -Recurse -Force "$temp\upd_src", $up -ErrorAction SilentlyContinue
  Expand-Archive $Zip "$temp\upd_src"
  New-Item -ItemType Directory -Force $up | Out-Null
  Move-Item "$temp\upd_src\$Name" (Join-Path $up "files")
  Set-Content (Join-Path $up "files\runtime\app\$mark") "架空の新しいバージョン"
  Set-Content (Join-Path $up "ready.json") '{"version": "999.0.0"}'
}
function PrevLeft() { (Test-Path "$exe.prev") -or (Test-Path (Join-Path $dir "runtime_prev")) }
function WaitClean() { if (Until 60 { -not (PrevLeft) }) { Ok "画面が出たのを確かめて、前の exe・runtime を片付けた" } else { Bad "前の exe・runtime が残っている" } }

Stage "UPDATED.txt"
$cfg = (Get-FileHash (Join-Path $dir "$($App.data)\config.json")).Hash
Launch $arg
if (WaitUi 90) { Ok "入れ替えて起動し直した（$(UiSec) 秒）" } else { Bad "アップデートのあと起動しない" }
if (Test-Path (Join-Path $rt "app\UPDATED.txt")) { Ok "runtime が新しいものに入れ替わった" } else { Bad "runtime が入れ替わっていない" }
WaitClean
if (-not (Test-Path $up)) { Ok "用意したものを片付けた" } else { Bad "runtime_update が残っている" }
if ((Get-FileHash (Join-Path $dir "$($App.data)\config.json")).Hash -eq $cfg) { Ok "設定はそのまま" } else { Bad "設定が変わった" }
if ((ShellLog) -match "\[update\].*入れ替えました") { Ok "入れ替えの記録がある" } else { Bad "入れ替えの記録が無い" }
if ((Alive) -eq 2) { Ok "入れ替えのあともウィンドウは1つ" } else { Bad "入れ替えのあと $(Alive) 個" }
Quit "入れ替えのあと"

# 新しい exe が壊れていて起動できないとき：前のものに戻して、そのまま起動する
Stage "BADEXE.txt"
Set-Content (Join-Path $up "files\$Name.exe") "こわれた exe"
Launch $arg
if (WaitUi 60) { Ok "新しい exe が起動できないときは、前のもので起動する（$(UiSec) 秒）" } else { Bad "新しい exe が起動できないときに戻らない" }
if (-not (Test-Path (Join-Path $rt "app\BADEXE.txt")) -and -not (PrevLeft)) { Ok "exe・runtime が前のものに戻った" } else { Bad "exe・runtime が前のものに戻っていない" }
Quit "壊れた exe から戻したあと"

# 新しい exe が、起動してもすぐ終わってしまうとき（部品が足りない・ウイルス対策ソフトに止められた など）
Stage "DIES.txt"
Copy-Item -Force "$env:SystemRoot\System32\whoami.exe" (Join-Path $up "files\$Name.exe")
Launch $arg
if (WaitUi 60) { Ok "新しい exe がすぐ終わるときも、前のもので起動する（$(UiSec) 秒）" } else { Bad "新しい exe がすぐ終わるときに戻らない" }
if (-not (Test-Path (Join-Path $rt "app\DIES.txt")) -and -not (PrevLeft)) { Ok "exe・runtime が前のものに戻った（2回目）" } else { Bad "exe・runtime が前のものに戻っていない（2回目）" }
Quit "すぐ終わる exe から戻したあと"

# 新しいエンジンが動かないとき：前のバージョンに自動で戻る
Stage "BROKEN.txt"
Set-Content (Join-Path $up "files\runtime\app\$($App.pyc)") "こわれたファイル"
Launch $arg
if (WaitUi 150) { Ok "動かないバージョンから戻って起動した（$(UiSec) 秒）" } else { Bad "動かないバージョンに入れ替わったまま起動しない" }
if ((Test-Path (Join-Path $rt "app\UPDATED.txt")) -and -not (Test-Path (Join-Path $rt "app\BROKEN.txt"))) { Ok "runtime が前のものに戻った" } else { Bad "runtime が前のものに戻っていない" }
if ((Get-Content "$rt\update_failed.txt" -Raw -Encoding utf8 -ErrorAction SilentlyContinue) -match "前のバージョンに戻しました") { Ok "戻した理由の記録がある" } else { Bad "戻した理由の記録が無い" }
if (Test-Path "$rt\update_skip.json") { Ok "同じバージョンを自動で入れ直さない" } else { Bad "update_skip.json が無い" }
if ((Alive) -eq 2) { Ok "戻したあともウィンドウは1つ" } else { Bad "戻したあと $(Alive) 個" }
Start-Sleep 2      # 描き終わってから撮る
Shot "5-rollback"

# Windows の終了・サインアウト：エンジンに後片付けをしてもらって終わる
$t = [W]::FindClass((MyPid), "Tao Thread Event Target")
if ($t -ne [IntPtr]::Zero) {
  [W]::PostMessage($t, 0x0016, [IntPtr]1, [IntPtr]::Zero) | Out-Null   # WM_ENDSESSION
  if ((WaitEnd 15) -and (Get-Content "$rt\last_run.log" -Raw -Encoding utf8) -match "終了します") { Ok "Windows の終了で、エンジンも後片付けして終わる" }
  else { Bad "Windows の終了でエンジンが残る（$(Alive)）"; Get-Process -Name "$Name*" | Stop-Process -Force }
} else { Bad "Windows の終了を試せない"; Quit "戻したあと" }
Copy-Item "$rt\shell.log" (Join-Path $Out "shell_after_rollback.log") -ErrorAction SilentlyContinue

# ---------------- いま配っているバージョンから、このバージョンへ（会場の PC で実際に起きる入れ替え）
if ($Prev) {
  Expand-Archive $Prev "$temp\配布中のバージョン"
  Place "$temp\配布中のバージョン"
  if ($Kind -eq "GATE") { Config $dir }
  New-Item -ItemType Directory -Force (Join-Path $dir $App.data) | Out-Null
  Set-Content (Join-Path $dir "$($App.data)\update.json") '{"auto": false}'     # 本物のアップデートと重ならないように
  Launch $arg
  $p = WaitPing 90
  Write-Host "配布中のバージョン: v$($p.version)"
  $own = Test-Path "$rt\shell.log"        # 専用のウィンドウで動くバージョンか（SCOUT 1.17・SADDLE 1.6 までは Chrome / Edge）
  if ($own) { WaitUi | Out-Null } else { Start-Sleep 8 }
  Shot "6-previous"
  if ($Kind -eq "GATE" -and $p.version -eq "1.12.23") { $h = [W]::Find((MyPid), $App.title); Write-Host "（参考）v1.12.23 で発表順のドラッグ: $(TryReorder)" }
  # 前のバージョンが動いたまま、別の場所に展開した新しいバージョンを起動：前のものが終わって入れ替わる
  Place "$temp\試験 用 フォルダ"
  Launch
  if (WaitPing 90 $Ver) { Ok "前のバージョンが動いていても、新しいほうに入れ替わる" } else { Bad "前のバージョンが動いていると、新しいほうが起動しない" }
  if (WaitUi) { Ok "新しいほうの画面が出た" } else { Bad "新しいほうの画面が出ない" }
  if (Until 10 { (Alive) -eq 2 }) { Ok "前のものは終わった" } else { Bad "前のものが残っている（$(Alive)）" }
  Quit "入れ替わったあと"
  Get-Process msedge, chrome -ErrorAction SilentlyContinue | Stop-Process -Force
  Place "$temp\配布中のバージョン"
  if ($own) { Stage "FROM_RELEASE.txt" }                            # 自動アップデート：前のバージョンの exe が、用意されたものに入れ替える
  else { Expand-Archive -Force $Zip "$temp\配布中のバージョン" }    # 手で入れ替える：同じ場所に、新しい zip を上書きで展開する
  Launch
  if (WaitPing 120 $Ver) { Ok "配布中のバージョン（v$($p.version)）から v$Ver に入れ替わった" } else { Bad "配布中のバージョンから入れ替わらない（$((Ping).version)）" }
  if (WaitUi) { Ok "入れ替わったあと、画面が出た" } else { Bad "入れ替わったあと、画面が出ない" }
  if ($own) { WaitClean }
  $r = @((Api "/api/config").config.roots)
  if ($r.Count -eq 1 -and $r[0].path -eq $root) { Ok "設定を引き継いだ" } else { Bad "設定が変わった（$($r | ConvertTo-Json -Compress)）" }
  if ((Alive) -eq 2) { Ok "ウィンドウは1つ" } else { Bad "$(Alive) 個動いている" }
  Start-Sleep 2
  Shot "7-from-release"
  Quit "配布中のバージョンから入れ替えたあと"
  Copy-Item "$rt\shell.log" (Join-Path $Out "shell_from_release.log") -ErrorAction SilentlyContinue
}

# ---------------- WebView2 の準備ができない PC：1分ほど待ってから、これまでの形（Chrome / Edge）で開く
Place "$temp\試験 用 フォルダ"
Get-Process msedge, chrome -ErrorAction SilentlyContinue | Stop-Process -Force
Set-Content "$temp\ふさぐ" "架空のデータ"
$env:WEBVIEW2_USER_DATA_FOLDER = "$temp\ふさぐ"      # 画面の記録の場所に、同じ名前のファイルがある：WebView2 の準備ができない
Launch $arg
function Browser() { Get-Process msedge, chrome -ErrorAction SilentlyContinue | Where-Object { $_.MainWindowTitle -like "*$($App.title)*" } | Select-Object -First 1 }
$win = Until 120 { Browser }
$sec = [int](([DateTimeOffset]::UtcNow.ToUnixTimeMilliseconds() - $t0) / 1000)
if ((WaitPing 10 $Ver) -and $win) { Ok "ウィンドウの準備ができないときは、$($win.ProcessName) で開く（$sec 秒）" } else { Bad "ウィンドウの準備ができないときに開かない（$((Ping).version)）" }
$h = [W]::Find((MyPid), $App.title)
if ($h -eq [IntPtr]::Zero -or -not [W]::IsWindowVisible($h)) { Ok "準備できなかったウィンドウは隠れている" } else { Bad "準備できなかったウィンドウが残っている" }
(ShellLog).Substring($mark) -split "`n" | ForEach-Object { Write-Host "    $_" }
Start-Sleep 2
Shot "8-no-window"
if ($win) {   # ブラウザのウィンドウを閉じて、もう一度起動すると、また開く
  $win.CloseMainWindow() | Out-Null
  Until 10 { -not (Browser) } | Out-Null
  Start-Process $exe | Out-Null
  if ((Until 20 { Browser }) -and (Until 10 { (Alive) -eq 2 })) { Ok "もう一度起動すると、また開く" } else { Bad "もう一度起動しても開かない（$(Alive)）" }
}
$env:WEBVIEW2_USER_DATA_FOLDER = ""
try { Api "/api/quit" "{}" | Out-Null } catch { Bad "終了を頼めない: $_" }
if (WaitEnd 30) { Ok "終了した（Chrome / Edge で開いたあと）" } else { Bad "終わらない（Chrome / Edge で開いたあと）" }
Write-Host "うまくいかなかったもの：$script:fail"
exit $script:fail
