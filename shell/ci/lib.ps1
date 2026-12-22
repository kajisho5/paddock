# Windows での起動確認の共通部品（smoke.ps1・after_release.ps1 から読み込む）
$ErrorActionPreference = "Continue"
$script:fail = 0
function Ok($m) { Write-Host "OK $m" }
function Bad($m) {   # うまくいかなかったこと：そのときの画面と記録も残す
  $script:fail++
  Write-Host "::error::$m"
  Shot "ng-$script:fail"
  (ShellLog) -split "`n" | Select-Object -Last 6 | ForEach-Object { Write-Host "    $_" }
}

# アプリごとの違い
$Apps = @{
  GATE   = @{ title = "PADDOCK GATE"; port = 8797; pyc = "sw_nas_operator.pyc"; data = "sw_nas_operator_data"; src = "sw_nas_operator.py" }
  SCOUT  = @{ title = "PADDOCK SCOUT"; port = 8790; pyc = "sw_nas_watch.pyc"; data = "sw_nas_watch_data"; src = "sw_nas_watch.py" }
  SADDLE = @{ title = "PADDOCK SADDLE"; port = 8795; pyc = "sw_nas_reception.pyc"; data = "sw_nas_reception_data"; src = "sw_nas_reception.py" }
}

Add-Type -AssemblyName System.Windows.Forms, System.Drawing, UIAutomationClient, UIAutomationTypes
Add-Type @"
using System; using System.Collections.Generic; using System.Runtime.InteropServices; using System.Text;
public static class W {
  public delegate bool EnumProc(IntPtr h, IntPtr l);
  [DllImport("user32.dll")] public static extern bool EnumWindows(EnumProc f, IntPtr l);
  [DllImport("user32.dll")] public static extern uint GetWindowThreadProcessId(IntPtr h, out uint pid);
  [DllImport("user32.dll", CharSet=CharSet.Unicode)] public static extern int GetWindowText(IntPtr h, StringBuilder s, int n);
  [DllImport("user32.dll", CharSet=CharSet.Unicode)] public static extern int GetClassName(IntPtr h, StringBuilder s, int n);
  [DllImport("user32.dll")] public static extern bool IsWindowVisible(IntPtr h);
  [DllImport("user32.dll")] public static extern IntPtr PostMessage(IntPtr h, uint m, IntPtr w, IntPtr l);
  [DllImport("user32.dll")] public static extern IntPtr GetWindowLongPtr(IntPtr h, int i);
  [DllImport("user32.dll")] public static extern IntPtr GetForegroundWindow();
  [DllImport("user32.dll")] public static extern bool SetForegroundWindow(IntPtr h);
  [DllImport("user32.dll")] public static extern bool ShowWindow(IntPtr h, int n);
  [DllImport("user32.dll")] public static extern bool SetWindowPos(IntPtr h, IntPtr a, int x, int y, int w, int t, uint f);
  [DllImport("user32.dll")] public static extern bool SetCursorPos(int x, int y);
  [DllImport("user32.dll")] public static extern void mouse_event(uint f, int x, int y, uint d, IntPtr e);
  [StructLayout(LayoutKind.Sequential)] public struct RECT { public int L, T, R, B; }
  [StructLayout(LayoutKind.Sequential)] public struct PT { public int X, Y; }
  [DllImport("user32.dll")] public static extern bool GetWindowRect(IntPtr h, out RECT r);
  [DllImport("user32.dll")] public static extern IntPtr WindowFromPoint(PT p);
  [DllImport("user32.dll")] public static extern IntPtr GetAncestor(IntPtr h, uint f);
  public static string Text(IntPtr h) { var s = new StringBuilder(256); GetWindowText(h, s, 256); return s.ToString(); }
  public static string Class(IntPtr h) { var s = new StringBuilder(128); GetClassName(h, s, 128); return s.ToString(); }
  public static uint Pid(IntPtr h) { uint p; GetWindowThreadProcessId(h, out p); return p; }
  public static IntPtr Find(uint pid, string part) {
    IntPtr found = IntPtr.Zero;
    EnumWindows((h, l) => { if (Pid(h) == pid && Text(h).Contains(part)) { found = h; return false; } return true; }, IntPtr.Zero);
    return found;
  }
  public static IntPtr FindClass(uint pid, string part) {
    IntPtr found = IntPtr.Zero;
    EnumWindows((h, l) => { if (Pid(h) == pid && Class(h).Contains(part)) { found = h; return false; } return true; }, IntPtr.Zero);
    return found;
  }
  // 見えているウィンドウの一覧（場所・大きさ・種類・題）
  public static List<string> List() {
    var r = new List<string>();
    EnumWindows((h, l) => { RECT q; if (IsWindowVisible(h) && GetWindowRect(h, out q) && q.R > q.L && q.B > q.T)
      r.Add(Pid(h) + " " + q.L + "," + q.T + " " + (q.R - q.L) + "x" + (q.B - q.T) + " [" + Class(h) + "] " + Text(h)); return true; }, IntPtr.Zero);
    return r;
  }
  // 通知（WebView2 が画面の右下に出すもの）の場所
  public static int[] Popup() {
    int[] f = null;
    EnumWindows((h, l) => { RECT q; if (IsWindowVisible(h) && Class(h) == "Chrome_WidgetWin_1" && Text(h) == "" && GetWindowRect(h, out q) && q.R - q.L == 360) { f = new int[] { q.L, q.T, q.R, q.B }; return false; } return true; }, IntPtr.Zero);
    return f;
  }
  public static bool Top(IntPtr h) { return ((long)GetWindowLongPtr(h, -20) & 0x8) != 0; }
  // ウィンドウの真ん中に見えているのが、そのアプリ自身か
  public static bool Visible(IntPtr h, uint pid) {
    RECT r; if (!GetWindowRect(h, out r)) return false;
    PT p; p.X = (r.L + r.R) / 2; p.Y = (r.T + r.B) / 2;
    return Pid(GetAncestor(WindowFromPoint(p), 2)) == pid;
  }
  public static void Down() { mouse_event(0x0002, 0, 0, 0, IntPtr.Zero); }
  public static void Up() { mouse_event(0x0004, 0, 0, 0, IntPtr.Zero); }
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
# 条件がそろうまで待つ（最大 $sec 秒）。そろったら、その値を返す
function Until($sec, [scriptblock]$cond) {
  $limit = (Get-Date).AddSeconds($sec)
  while ($true) {
    $v = & $cond
    if ($v) { return $v }
    if ((Get-Date) -gt $limit) { return $null }
    Start-Sleep -Milliseconds 250
  }
}
function Count($n) { @(Get-Process -Name $n -ErrorAction SilentlyContinue).Count }
# 起動したもの（画面の exe ＋ エンジン）の数
function Alive() { (Count $Name) + (Count "${Name}_core") }

# アプリの置き場所を決める（$dir・$exe・$rt・$up）
function Place($folder) {
  $script:dir = Join-Path $folder $Name
  $script:exe = Join-Path $dir "$Name.exe"
  $script:rt = Join-Path $dir "runtime"
  $script:up = Join-Path $dir "runtime_update"
}
function ShellLog() { return "" + (Get-Content "$rt\shell.log" -Raw -Encoding utf8 -ErrorAction SilentlyContinue) }
# 起動する（$mark：この起動より前の記録の長さ、$t0：起動した時刻）
function Launch($a = $null) {
  $script:mark = (ShellLog).Length
  $script:t0 = [DateTimeOffset]::UtcNow.ToUnixTimeMilliseconds()
  if ($a) { Start-Process $exe -ArgumentList $a | Out-Null } else { Start-Process $exe | Out-Null }
}
# いまの起動のあとに、画面が出たか（入れ替え・戻しで起動し直したときは、いちばん新しい起動のあとか）
function Connected() {
  $t = ShellLog
  $u = $t.LastIndexOf("画面とつながりました", [StringComparison]::Ordinal)
  return $u -ge $mark -and $u -gt $t.LastIndexOf("起動（ポート", [StringComparison]::Ordinal)
}
function WaitUi($sec = 60) { return [bool](Until $sec { Connected }) }
function UiSec() {   # 起動してから画面が出るまでの秒数（exe を起動した時刻から、画面がウィンドウを呼ぶまで）
  $m = [regex]::Matches((ShellLog), '(?m)^\[(\d+)\.(\d{3})\] 画面とつながりました')
  if (-not $m.Count) { return $null }
  $x = $m[$m.Count - 1]
  return [math]::Round(([int64]($x.Groups[1].Value + $x.Groups[2].Value) - $t0) / 1000, 1)
}
function Ping() {
  # 待ち受けていないポートへの接続は、Windows では2秒ほど待たされるので、先に一覧を見る
  if (-not ([System.Net.NetworkInformation.IPGlobalProperties]::GetIPGlobalProperties().GetActiveTcpListeners() | Where-Object Port -eq $App.port)) { return $null }
  try { return Invoke-RestMethod "$Base/api/ping" -TimeoutSec 2 } catch { return $null }
}
# 応えるまで待つ（$want を渡すと、そのバージョンが応えるまで）
function WaitPing($sec, $want = "") {
  return Until $sec { $p = Ping; if ($p -and $p.app -eq $App.title -and (-not $want -or $p.version -eq $want)) { $p } }
}
# ページのトークンを取って、API を呼ぶ
function Api($path, $body = $null) {
  $page = (Invoke-WebRequest -UseBasicParsing "$Base/").Content
  $h = @{ "X-SW-Token" = [regex]::Match($page, '"?token"?:\s*"([^"]+)"').Groups[1].Value }
  if ($null -eq $body) { return Invoke-RestMethod "$Base$path" -Headers $h }
  return Invoke-RestMethod "$Base$path" -Method POST -Headers $h -ContentType "application/json; charset=utf-8" -Body ([Text.Encoding]::UTF8.GetBytes($body))
}
function WaitEnd($sec) { return [bool](Until $sec { (Alive) -eq 0 }) }
# 終了（タスクバーのアイコンの［終了］と同じ頼み方）
function Quit($when) {
  $key = ("" + (Get-Content "$rt\shell.key" -Raw -ErrorAction SilentlyContinue)).Trim()
  try { Invoke-RestMethod "$Base/api/shell/quit" -Method POST -Headers @{ "X-SW-Shell" = $key } -ContentType "application/json" -Body "{}" | Out-Null } catch { Bad "終了を頼めない（$when）: $_" }
  if (WaitEnd 30) { Ok "終了した（$when）" } else { Bad "終わらない（$when）"; Get-Process -Name "$Name*" | Stop-Process -Force }
}
