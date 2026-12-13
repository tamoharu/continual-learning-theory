# 継続学習の形式証明

[理論ノート](../docs/theory/README.md) ／ [記憶量の主定理と証明の流れ](../docs/theory/memory_lean.md) ／ [命題・仮定・未証明部分の対応表](../docs/theory/formal.md)

Lean 4.30.0 と Mathlib v4.30.0 を使用する。Lean の版は [lean-toolchain](lean-toolchain)、依存先のコミットは [lake-manifest.json](lake-manifest.json) に固定した。環境の再構築には elan、Git、Bash と依存先への通信が必要。ここでの検査には GPU や実験データを使わない。

リポジトリのルートから以下を実行する。

```bash
./formal/check.sh
```

[check.sh](check.sh) はユーザーの ~/.elan/bin を実行中だけ PATH に追加する。初回は必要な Mathlib キャッシュを取得する。各ソースが [ルート](ContinualLearning.lean) に含まれることを確認し、警告をエラーとしてビルドした後、[Audit.lean](Audit.lean) で ContinualLearning 配下の各モジュールに由来する宣言（非公開の補題を含む）の推移的な公理依存を検査する。許可する標準公理は propext、Classical.choice、Quot.sound。独自公理や sorryAx を含めば失敗する。

個別に調べる場合はこのディレクトリで以下を実行する。

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build ContinualLearning.Memory ContinualLearning.Types
lake env lean ContinualLearning/Memory.lean
```

## 証明を追加するとき

1. 原稿の定義域・量化・単位・乱数分布を特定する。有限近似に限定した場合は対応表にも書く。
2. ContinualLearning 名前空間内の既存ファイルへ追記する。新しいモジュールは ContinualLearning.lean に import を追加する。
3. ./check.sh を通す。仮定が結論を先取りしていないか、定理文と原稿を別に読み合わせる。
4. 対応表に定理名と残る差分を記録する。自動生成される等式補題を手書きの定理数に加えない。
