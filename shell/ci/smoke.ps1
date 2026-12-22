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

# ---------------- 架空の NAS（このPCの共有フォルダ）
$nas = Join-Path $env:RUNNER_TEMP "nas"
$ses = "$nas\架空学会\第1会場\S01 0900-1000 架空セッション"
foreach ($n in "001_架空 一郎", "002_架空 二郎", "003_架空 三郎") { New-Item -ItemType Directory -Force "$ses\$n" | Out-Null; Set-Content "$ses\$n\発表.pdf" "架空のデータ" }
New-SmbShare -Name "nas" -Path $nas -FullAccess Everyone | Out-Null
$root = "\\localhost\nas\架空学会"

# ---------------- 展開（日本語・空白の入った場所でも動くか）
$dst = Join-Path $env:RUNNER_TEMP "試験 用 フォルダ"
Expand-Archive $Zip $dst
Place $dst
$copyTo = Join-Path $env:RUNNER_TEMP "講演資料"
$arg = "--root `"$root`" --depth 3"
function Config($d) {   # GATE は、会場とコピー先を設定したところから始める
  New-Item -ItemType Directory -Force (Join-Path $d $App.data) | Out-Null
  $c = @{ roots = @(@{ id = "r00000001"; path = $root; label = "架空学会"; depth = 3; enabled = $true }); poll_sec = 1; settle_sec = 0
    op = @{ enabled = $true; root = "r00000001"; venue = "第1会場"; dests = @(@{ id = "d00000001"; path = $copyTo; enabled = $true; label = "このPC" }) } }
  Set-Content (Join-Path $d "$($App.data)\config.json") ($c | ConvertTo-Json -Depth 6) -Encoding utf8
}
if ($Kind -eq "GATE") { Config $dir; $arg = $null }

function Launch($a = $arg) {
  $script:t0 = [DateTimeOffset]::UtcNow.ToUnixTimeMilliseconds()
  if ($a) { Start-Process $exe -ArgumentList $a | Out-Null } else { Start-Process $exe | Out-Null }
}
function UiSec() {   # 起動してから画面が出るまでの秒数（exe を起動した時刻から、画面がウィンドウを呼ぶまで）
  $m = [regex]::Matches((ShellLog), '(?m)^\[(\d+)\.(\d{3})\] 画面とつながりました')
  if (-not $m.Count) { return $null }
  $x = $m[$m.Count - 1]
  return [math]::Round(([int64]($x.Groups[1].Value + $x.Groups[2].Value) - $t0) / 1000, 1)
}
function Win() { $p = Get-Process -Name $Name -ErrorAction SilentlyContinue | Select-Object -First 1; if ($p) { return [W]::Find([uint32]$p.Id, $App.title) }; return [IntPtr]::Zero }
function Close-Win($h) { [W]::PostMessage($h, 0x0010, [IntPtr]::Zero, [IntPtr]::Zero) | Out-Null }   # WM_CLOSE

# ---------------- 起動
if ($Kind -eq "GATE") { $env:PADDOCK_SELFTEST = "1" }
Launch
$p = WaitPing 90
if ($p -and $p.version -eq $Ver) { Ok "エンジンが応える（v$($p.version)）" } else { Bad "エンジンが応えない（$($p | ConvertTo-Json -Compress)）" }
if (WaitUi) { Ok "画面が出た：展開した直後の1回目 $(UiSec) 秒" } else { Bad "画面が出ない" }
$h = Win
$id = [uint32](Get-Process -Name $Name | Select-Object -First 1).Id
if ($h -ne [IntPtr]::Zero -and [W]::IsWindowVisible($h)) { Ok "ウィンドウが出た（$([W]::Text($h))）" } else { Bad "ウィンドウが見つからない" }

if ($Kind -eq "GATE") {   # 常に最前面（exe の中の試験）
  for ($i = 0; $i -lt 60 -and -not (Test-Path "$rt\selftest.txt"); $i++) { Start-Sleep 1 }
  $env:PADDOCK_SELFTEST = ""
  $t = "" + (Get-Content "$rt\selftest.txt" -Raw -ErrorAction SilentlyContinue); Write-Host $t
  if ($t -match "TOPMOST_BEFORE=true") { Ok "常に最前面（既定）" } else { Bad "常に最前面になっていない" }
  if ($t -match "TOPMOST_DURING_OPEN=false") { Ok "開くときは最前面を外す" } else { Bad "開くときに最前面が外れない" }
  if ($t -match "FOREGROUND_IS_GATE=false") { Ok "開いたウィンドウが前に出た" } else { Bad "開いたウィンドウが前に出ない" }
  if ($t -match "TOPMOST_AFTER_RETURN=true") { Ok "GATE に戻ると最前面に戻る" } else { Bad "GATE に戻っても最前面に戻らない" }
  Get-Process notepad -ErrorAction SilentlyContinue | Stop-Process -Force
}
$n = 0
for ($i = 0; $i -lt 60 -and $n -lt 3; $i++) { try { $n = @((Api "/api/state").roots[0].groups).Count } catch { }; Start-Sleep 1 }
if ($n -eq 3) { Ok "共有フォルダの演者を読めた" } else { Bad "共有フォルダの演者を読めない（$n）" }
if ($Kind -eq "GATE") {
  for ($i = 0; $i -lt 40 -and @(Get-ChildItem $copyTo -Recurse -Filter 発表.pdf -ErrorAction SilentlyContinue).Count -lt 3; $i++) { Start-Sleep 1 }
  if (@(Get-ChildItem $copyTo -Recurse -Filter 発表.pdf -ErrorAction SilentlyContinue).Count -eq 3) { Ok "コピー先へコピーした" } else { Bad "コピー先へコピーされない" }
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
  $r = [System.Windows.Automation.AutomationElement]::FromHandle($h)
  for ($i = 0; $i -lt $sec * 2; $i++) {
    $found = foreach ($e in $r.FindAll([System.Windows.Automation.TreeScope]::Descendants, [System.Windows.Automation.Condition]::TrueCondition)) {
      try { if ($e.Current.Name -eq $text -and $e.Current.BoundingRectangle.Width -gt 0) { $e.Current.BoundingRectangle } } catch { }
    }
    if ($found) { return @($found | Sort-Object X)[0] }
    Start-Sleep -Milliseconds 500
  }
  return $null
}
function Move-To($x, $y) { [W]::SetCursorPos([int]$x, [int]$y) | Out-Null; Start-Sleep -Milliseconds 40 }
function Drag($x1, $y1, $x2, $y2) {
  Move-To $x1 $y1; Start-Sleep -Milliseconds 200; [W]::Down(); Start-Sleep -Milliseconds 200
  foreach ($k in 1..25) { Move-To ($x1 + ($x2 - $x1) * $k / 25) ($y1 + ($y2 - $y1) * $k / 25) }
  Start-Sleep -Milliseconds 400; [W]::Up(); Start-Sleep 1
}
function Click($r) { Move-To ($r.X + $r.Width / 2) ($r.Y + $r.Height / 2); [W]::Down(); Start-Sleep -Milliseconds 60; [W]::Up(); Start-Sleep 1 }
function TryReorder() {   # 1番目の演者を、3番目の下へドラッグ → 並びが変わったか
  $a = El "架空 一郎"; $c = El "架空 三郎"
  if (-not $a -or -not $c) { Write-Host "（演者の行が見つからない）"; return $false }
  Drag ($a.X + $a.Width / 2) ($a.Y + $a.Height / 2) ($c.X + $c.Width / 2) ($c.Y + $c.Height + 6)
  $a = El "架空 一郎"; $c = El "架空 三郎"
  return $a.Y -gt $c.Y
}

if ($Kind -eq "GATE") {
  if (TryReorder) { Ok "発表順をドラッグで変えられる" } else { Bad "発表順をドラッグで変えられない" }
  Shot "2-reorder"
  # 同じ画面に全画面のウィンドウ（スライドショーなど）が出たら、最前面をやめる。消えたら戻す
  $fs = Start-Process pwsh -PassThru -WindowStyle Hidden -ArgumentList "-NoProfile", "-Command", "Add-Type -AssemblyName System.Windows.Forms; `$f = New-Object System.Windows.Forms.Form; `$f.Text='架空の全画面'; `$f.FormBorderStyle='None'; `$f.WindowState='Maximized'; `$f.Show(); `$t=[DateTime]::Now; while(([DateTime]::Now-`$t).TotalSeconds -lt 18){ [System.Windows.Forms.Application]::DoEvents(); Start-Sleep -Milliseconds 50 }"
  for ($i = 0; $i -lt 30 -and [W]::Top($h); $i++) { Start-Sleep -Milliseconds 500 }   # 出るまで待つ（CI の PC が遅いときもある）
  Start-Sleep 1
  Shot "3-fullscreen"
  if (-not [W]::Top($h)) { Ok "全画面のウィンドウがあると最前面をやめる" } else { Bad "全画面のウィンドウがあっても最前面のまま" }
  if (-not [W]::Visible($h, $id)) { Ok "全画面のウィンドウの後ろに回る" } else { Bad "全画面のウィンドウの上に GATE が見えている" }
  $fs | Wait-Process -Timeout 20 -ErrorAction SilentlyContinue
  Start-Sleep 3
  if ([W]::Top($h)) { Ok "全画面のウィンドウが消えると最前面に戻る" } else { Bad "全画面のウィンドウが消えても最前面に戻らない" }
}

if ($Kind -eq "SCOUT") {   # 通知：新しいファイルが届いたら知らせる
  $before = [W]::List()
  Set-Content "$ses\002_架空 二郎\差し替え.pdf" "架空のデータ その2"
  $new = @()
  for ($i = 0; $i -lt 40 -and -not $new.Count; $i++) { Start-Sleep -Milliseconds 500; $new = @([W]::List() | Where-Object { $before -notcontains $_ -and $_ -notmatch "PADDOCK SCOUT|新着" }) }
  Start-Sleep 1
  Write-Host "新しく出たウィンドウ:"; $new | ForEach-Object { Write-Host "  $_" }
  Shot "2-notify"
  if ($new.Count) { Ok "通知が出た" } else { Bad "通知が出ない" }
  Write-Host "題: $([W]::Text($h))"
  Start-Sleep 8
  Write-Host "8秒後:"; [W]::List() | Where-Object { $before -notcontains $_ } | ForEach-Object { Write-Host "  $_" }
  Shot "3-notify-later"
}

if ($Kind -eq "SADDLE") {   # ほかのアプリからファイルをドロップ → 受け取る
  $file = Join-Path $env:RUNNER_TEMP "差し替え.pdf"; Set-Content $file "架空のデータ その2"
  [W]::SetWindowPos($h, [IntPtr]::Zero, 220, 0, 800, 720, 0x0004) | Out-Null
  Start-Sleep 2
  $r = El "002_架空 二郎"
  if ($r) { Click $r } else { Bad "演者の行が見つからない" }
  $src = Start-Process pwsh -PassThru -WindowStyle Hidden -ArgumentList "-NoProfile", "-Command", "Add-Type -AssemblyName System.Windows.Forms; `$f = New-Object System.Windows.Forms.Form; `$f.Text='架空のエクスプローラー'; `$f.StartPosition='Manual'; `$f.SetBounds(0,300,210,160); `$f.TopMost=`$true; `$d = New-Object System.Windows.Forms.DataObject; `$c = New-Object System.Collections.Specialized.StringCollection; [void]`$c.Add('$file'); `$d.SetFileDropList(`$c); `$f.Add_MouseDown({ [void]`$f.DoDragDrop(`$d, 'Copy') }); [System.Windows.Forms.Application]::Run(`$f)"
  Start-Sleep 5
  $z = El "ここにファイル・フォルダをドロップ"
  if ($z) { Drag 100 400 ($z.X + $z.Width / 2) ($z.Y + $z.Height / 2) } else { Bad "ドロップする場所が見つからない" }
  $q = "root=$((Api "/api/state").roots[0].id)&group=$([uri]::EscapeDataString("第1会場/S01 0900-1000 架空セッション/002_架空 二郎"))"
  $got = $null
  for ($i = 0; $i -lt 30 -and -not $got; $i++) { Start-Sleep 1; $got = (Api "/api/rx/tray?$q") | ConvertTo-Json -Depth 6 -Compress; if ($got -notmatch "差し替え") { $got = $null } }
  if ($got) { Ok "ドロップしたファイルを受け取った" } else { Bad "ドロップしたファイルを受け取れない" }
  Shot "2-drop"
  $src | Stop-Process -Force -ErrorAction SilentlyContinue
}

# ---------------- 閉じる
Close-Win $h
Start-Sleep 3
if (-not [W]::IsWindowVisible($h) -and (Alive) -eq 2 -and (Ping)) { Ok "閉じるとウィンドウが隠れ、裏で動いている" } else { Bad "閉じたときの動きがおかしい（$(Alive)）" }
Start-Process $exe | Out-Null
Start-Sleep 4
if ([W]::IsWindowVisible($h) -and (Alive) -eq 2) { Ok "もう一度起動するとウィンドウが出る" } else { Bad "もう一度起動してもウィンドウが出ない" }
for ($i = 0; $i -lt 20 -and (Ping).clients -lt 1; $i++) { Start-Sleep 1 }
if ((Ping).clients -ge 1) { Ok "画面とつながっている" } else { Bad "画面とつながらない" }
Shot "4-reopen"
if ($Kind -eq "SCOUT") {
  Close-Win $h
  $t1 = Get-Date
  if (WaitEnd 70) { Ok "閉じたままにすると終わる（$([int]((Get-Date) - $t1).TotalSeconds) 秒）" } else { Bad "閉じたままにしても終わらない" }
  Launch
  if (WaitUi) { Ok "起動し直した" } else { Bad "起動し直せない" }
  # exe が強制終了されたら、エンジンも残らない
  Get-Process -Name $Name | Stop-Process -Force
  if (WaitEnd 10) { Ok "強制終了すると、エンジンも終わる" } else { Bad "強制終了したあとにエンジンが残る" }
  Launch
  if (WaitUi) { Ok "強制終了のあとも起動できる" } else { Bad "強制終了のあと起動できない" }
}
Quit "アイコンの［終了］"

# ---------------- 起動にかかる時間（2回目以降）
Launch
if (WaitUi) {
  $s = UiSec
  if ($s -le 3) { Ok "起動から画面が出るまで $s 秒（目標 3 秒以内）" } else { Write-Host "::warning::$Kind の起動から画面が出るまで $s 秒（目標 3 秒以内）" }
  $tail = (ShellLog) -split "`n"; $tail[-6..-1] | ForEach-Object { Write-Host "    $_" }
} else { Bad "画面が出ない（2回目以降の起動）" }
Quit "起動時間を測ったあと"
Copy-Item "$rt\shell.log", "$rt\last_run.log", "$rt\selftest.txt" $Out -ErrorAction SilentlyContinue

# ---------------- アップデートの入れ替え：エンジンが用意したもの（runtime_update）を、次の起動で入れ替えて起動し直す
function Stage($mark) {   # エンジンが用意したのと同じ置き方をする
  $tmp = Join-Path $env:RUNNER_TEMP "upd_src"
  Remove-Item -Recurse -Force $tmp, $up -ErrorAction SilentlyContinue
  Expand-Archive $Zip $tmp
  New-Item -ItemType Directory -Force $up | Out-Null
  Move-Item (Join-Path $tmp $Name) (Join-Path $up "files")
  Set-Content (Join-Path $up "files\runtime\app\$mark") "架空の新しいバージョン"
  Set-Content (Join-Path $up "ready.json") '{"version": "999.0.0"}'
}
function PrevLeft() { (Test-Path "$exe.prev") -or (Test-Path (Join-Path $dir "runtime_prev")) }
function WaitClean() { for ($i = 0; $i -lt 60 -and (PrevLeft); $i++) { Start-Sleep 1 }; if (-not (PrevLeft)) { Ok "画面が出たのを確かめて、前の exe・runtime を片付けた（$i 秒）" } else { Bad "前の exe・runtime が残っている" } }

Stage "UPDATED.txt"
$cfg = Get-FileHash (Join-Path $dir "$($App.data)\config.json")
Launch
if (WaitPing 90) { Ok "入れ替えて起動し直した" } else { Bad "アップデートのあと起動しない" }
if (Test-Path (Join-Path $rt "app\UPDATED.txt")) { Ok "runtime が新しいものに入れ替わった" } else { Bad "runtime が入れ替わっていない" }
WaitClean
if (-not (Test-Path $up)) { Ok "用意したものを片付けた" } else { Bad "runtime_update が残っている" }
if ((Get-FileHash (Join-Path $dir "$($App.data)\config.json")).Hash -eq $cfg.Hash) { Ok "設定はそのまま" } else { Bad "設定が変わった" }
if ((ShellLog) -match "\[update\].*入れ替えました") { Ok "入れ替えの記録がある" } else { Bad "入れ替えの記録が無い" }
if ((Alive) -eq 2) { Ok "入れ替えのあともウィンドウは1つ" } else { Bad "入れ替えのあと $(Alive) 個" }
if (Connected) { Quit "入れ替えのあと" } else { Bad "入れ替えのあと画面が出ない"; Quit "入れ替えのあと" }

# 新しい exe が壊れていて起動できないとき：前のものに戻して、そのまま起動する
Stage "BADEXE.txt"
Set-Content (Join-Path $up "files\$Name.exe") "こわれた exe"
Launch
if ((WaitPing 60) -and (WaitUi) -and -not (Test-Path (Join-Path $rt "app\BADEXE.txt")) -and -not (PrevLeft)) { Ok "新しい exe が起動できないときは、前のもので起動する" } else { Bad "新しい exe が起動できないときに戻らない" }
Quit "壊れた exe から戻したあと"

# 新しいエンジンが動かないとき：前のバージョンに自動で戻る
Stage "BROKEN.txt"
Set-Content (Join-Path $up "files\runtime\app\$($App.pyc)") "こわれたファイル"
$t1 = Get-Date
Launch
if (WaitPing 150) { Ok "動かないバージョンから戻って起動した（$([int]((Get-Date) - $t1).TotalSeconds) 秒）" } else { Bad "動かないバージョンに入れ替わったまま起動しない" }
if ((Test-Path (Join-Path $rt "app\UPDATED.txt")) -and -not (Test-Path (Join-Path $rt "app\BROKEN.txt"))) { Ok "runtime が前のものに戻った" } else { Bad "runtime が前のものに戻っていない" }
if ((Get-Content "$rt\update_failed.txt" -Raw -Encoding utf8 -ErrorAction SilentlyContinue) -match "前のバージョンに戻しました") { Ok "戻した理由の記録がある" } else { Bad "戻した理由の記録が無い" }
if (Test-Path "$rt\update_skip.json") { Ok "同じバージョンを自動で入れ直さない" } else { Bad "update_skip.json が無い" }
if ((Alive) -eq 2) { Ok "戻したあともウィンドウは1つ" } else { Bad "戻したあと $(Alive) 個" }
if (WaitUi) { Ok "戻したあと、画面が出た" } else { Bad "戻したあと、画面が出ない" }
Start-Sleep 2      # 描き終わってから撮る
Shot "5-rollback"

# Windows の終了・サインアウト：エンジンに後片付けをしてもらって終わる
$t = [W]::FindClass([uint32](Get-Process -Name $Name | Select-Object -First 1).Id, "Tao Thread Event Target")
if ($t -ne [IntPtr]::Zero) {
  [W]::PostMessage($t, 0x0016, [IntPtr]1, [IntPtr]::Zero) | Out-Null   # WM_ENDSESSION
  if ((WaitEnd 15) -and (Get-Content "$rt\last_run.log" -Raw -Encoding utf8) -match "終了します") { Ok "Windows の終了で、エンジンも後片付けして終わる" } else { Bad "Windows の終了でエンジンが残る（$(Alive)）"; Get-Process -Name "$Name*" | Stop-Process -Force }
} else { Bad "Windows の終了を試せない"; Quit "戻したあと" }
Copy-Item "$rt\shell.log" (Join-Path $Out "shell_after_rollback.log") -ErrorAction SilentlyContinue

# ---------------- いま配っているバージョンから、このバージョンへ（会場の PC で実際に起きる入れ替え）
if ($Prev) {
  $new = $exe
  $dst = Join-Path $env:RUNNER_TEMP "配布中のバージョン"
  Expand-Archive $Prev $dst
  Place $dst
  if ($Kind -eq "GATE") { Config $dir }
  New-Item -ItemType Directory -Force (Join-Path $dir $App.data) | Out-Null
  Set-Content (Join-Path $dir "$($App.data)\update.json") '{"auto": false}'     # 本物のアップデートと重ならないように
  Launch
  $p = WaitPing 90
  Write-Host "配布中のバージョン: v$($p.version)"
  $shell = Test-Path "$rt\shell.log"        # 専用のウィンドウで動くバージョンか（SCOUT 1.17・SADDLE 1.6 までは Chrome / Edge）
  if ($shell) { WaitUi | Out-Null } else { Start-Sleep 8 }
  Shot "6-previous"
  if ($Kind -eq "GATE" -and $p.version -eq "1.12.23") { $h = Win; Write-Host "（参考）v1.12.23 で発表順のドラッグ: $(TryReorder)" }
  # 前のバージョンが動いたまま、別の場所に展開した新しいバージョンを起動：前のものが終わって入れ替わる
  Start-Process $new | Out-Null
  if (WaitPing 90 $Ver) { Ok "前のバージョンが動いていても、新しいほうに入れ替わる" } else { Bad "前のバージョンが動いていると、新しいほうが起動しない" }
  Start-Sleep 4
  if ((Alive) -eq 2) { Ok "前のものは終わった" } else { Bad "前のものが残っている（$(Alive)）" }
  Place (Join-Path $env:RUNNER_TEMP "試験 用 フォルダ"); WaitUi | Out-Null; Quit "入れ替わったあと"; Place $dst
  Get-Process msedge, chrome -ErrorAction SilentlyContinue | Stop-Process -Force
  if ($shell) {
    # 自動アップデート：前のバージョンの exe が、用意されたものに入れ替える
    Stage "FROM_RELEASE.txt"
    Launch $null
  } else {
    # 手で入れ替える：同じ場所に、新しい zip を上書きで展開する
    Expand-Archive -Force $Zip $dst
    Launch $null
  }
  if (WaitPing 120 $Ver) { Ok "配布中のバージョン（v$($p.version)）から v$Ver に入れ替わった" } else { Bad "配布中のバージョンから入れ替わらない（$((Ping).version)）" }
  if (WaitUi) { Ok "入れ替わったあと、画面が出た" } else { Bad "入れ替わったあと、画面が出ない" }
  if ($shell) { WaitClean }
  $r = (Api "/api/config").config.roots
  if (@($r).Count -eq 1 -and $r[0].path -eq $root) { Ok "設定を引き継いだ" } else { Bad "設定が変わった（$($r | ConvertTo-Json -Compress)）" }
  if ((Alive) -eq 2) { Ok "ウィンドウは1つ" } else { Bad "$(Alive) 個動いている" }
  Start-Sleep 2
  Shot "7-from-release"
  Quit "配布中のバージョンから入れ替えたあと"
  Copy-Item "$rt\shell.log" (Join-Path $Out "shell_from_release.log") -ErrorAction SilentlyContinue
}

# ---------------- ウィンドウを作れない PC（WebView2 が使えない など）：これまでの形（Chrome / Edge）で開く
if ($Kind -eq "GATE") {
  $wv = "$env:LOCALAPPDATA\com.seventhwell.paddock.gate"      # GATE の画面の記録の場所。ここをふさぐと、ウィンドウを作れない
  for ($i = 0; $i -lt 20 -and (Test-Path $wv); $i++) { Remove-Item -Recurse -Force $wv -ErrorAction SilentlyContinue; Start-Sleep -Milliseconds 500 }
  Set-Content $wv "ふさぐ"
  Launch $null
  $win = $null
  for ($i = 0; $i -lt 60 -and -not $win; $i++) { Start-Sleep 1; $win = Get-Process msedge, chrome -ErrorAction SilentlyContinue | Where-Object { $_.MainWindowTitle -like "*$($App.title)*" } | Select-Object -First 1 }
  if ((Ping) -and $win) { Ok "ウィンドウを作れないときは、$($win.ProcessName) で開く（$i 秒）" } else { Bad "ウィンドウを作れないときに開かない（$((Ping).version)）" }
  (ShellLog) -split "`n" | Select-Object -Last 5 | ForEach-Object { Write-Host "    $_" }
  Shot "8-no-window"
  try { Api "/api/quit" "{}" | Out-Null } catch { Bad "終了を頼めない: $_" }
  if (WaitEnd 30) { Ok "終了した（Chrome / Edge で開いたあと）" } else { Bad "終わらない（Chrome / Edge で開いたあと）" }
}
exit $script:fail
