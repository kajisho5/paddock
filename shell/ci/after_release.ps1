# リリースを出したあとの確認（GitHub Actions の Windows で）
#   1つ前のリリースを起動し、GitHub から新しいバージョンを取ってきて、［終了して入れ替える］で入れ替わるかを確かめる
param([Parameter(Mandatory = $true)][ValidateSet("GATE", "SCOUT", "SADDLE")][string]$Kind, [Parameter(Mandatory = $true)][string]$Prev,
  [Parameter(Mandatory = $true)][string]$Ver, [string]$Out = "after")
. "$PSScriptRoot/lib.ps1"
$App = $Apps[$Kind]; $Name = "PADDOCK_$Kind"; $Base = "http://127.0.0.1:$($App.port)"
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
$dst = Join-Path $env:RUNNER_TEMP "前のリリース"
Expand-Archive $Prev $dst
Place $dst
function End($code) {
  Copy-Item "$rt\shell.log", "$rt\last_run.log" $Out -ErrorAction SilentlyContinue
  Get-Process $Name, "${Name}_core" -ErrorAction SilentlyContinue | Stop-Process -Force
  exit $code
}
Start-Process $exe | Out-Null
$p = WaitPing 90
Write-Host "起動したバージョン: v$($p.version)"
if (-not $p -or $p.version -eq $Ver) { Bad "前のリリースが起動しない（v$($p.version)）"; End 1 }
# 更新の API：3つで共通（/api/update）。GATE 1.12 までは /api/op/update。どちらも無いものは、自動アップデートの無いバージョン
$api = $null
foreach ($x in "/api/update", "/api/op/update") { if (-not $api) { try { Api $x | Out-Null; $api = $x } catch { } } }
if (-not $api) { Write-Host "v$($p.version) には自動アップデートが無いため、確かめることはありません"; End 0 }
WaitUi | Out-Null
$u = $null
$i = 0
foreach ($try in 1..5) {      # 出したばかりのリリースが、GitHub の一覧に出るまで少しかかることがある
  Api $api '{"check": true}' | Out-Null
  for ($k = 0; $k -lt 180; $k++) { Start-Sleep 1; $i++; $u = Api $api; if ($k -ge 3 -and $u.state -in "ready", "error", "latest") { break } }
  Write-Host "$try 回目: state=$($u.state) ready=$($u.ready) latest=$($u.latest) $($u.msg)"
  if ($u.state -eq "ready" -and $u.ready -eq $Ver) { break }
  Start-Sleep 30
}
if ($u.state -ne "ready" -or $u.ready -ne $Ver) { Bad "新しいバージョンを用意できない（$($u.state) $($u.msg)）"; End 1 }
Ok "GitHub から v$Ver を取ってきて用意した（$i 秒）"
Api "$api/apply" "{}" | Out-Null
$t1 = Get-Date
if (-not (WaitPing 120 $Ver)) { Bad "［終了して入れ替える］で入れ替わらない（v$((Ping).version)）"; End 1 }
Ok "［終了して入れ替える］で v$Ver に入れ替わって起動した（$([int]((Get-Date) - $t1).TotalSeconds) 秒）"
if (WaitUi) { Ok "画面が出た" } else { Bad "画面が出ない"; End 1 }
Start-Sleep 2
Shot "updated"
End 0
