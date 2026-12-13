# 継続学習の理論と形式証明

**今の問いにまったく同じ答えを返す二つのモデルは、同じ訂正を受けた後も、同じ答えを返すべきだろうか。**

例えば、二つの履歴で過去の最適値がどちらも $w=1$ だったとする。過去の損失を $a(w-1)^2/2$、新しい損失を $w^2/2$ とすると、共同学習の最適値は $a/(a+1)$ になる。$a=1$ なら $0.5$、$a=9$ なら $0.9$ である。現在の最適値しか保存していない更新器には、この違いを復元できない。

このリポジトリでは、**将来の学習に必要な履歴をどう見分け、どれだけ残せばよいか**を扱う。日本語の理論ノート、数式による導出、反例、Lean 4 による形式証明を収録した。

[理論ノート T1–T16](docs/theory/README.md) · [全資料の目録](docs/theory/catalog.md) · [関連研究](docs/related_work.md) · [Lean で検査した範囲](docs/theory/formal.md)

## どこから読むか

| 関心 | 最初の一篇 | 詳しい導出 |
|---|---|---|
| 現在の予測で区別できない履歴 | [履歴の同値類](docs/theory/state.md) | [十分統計量と共同学習](docs/sufficient.md) |
| 未知の問いに答えられる条件 | [二つの模型の比較](docs/theory/capacity.md) | [二値線形規則](docs/parity.md) · [関係グラフ](docs/percolation.md) |
| 記憶量の下限と達成法 | [命題と証明の流れ](docs/theory/memory_lean.md) | [数学的導出](docs/graph_bits.md) · [Lean の主定理](formal/ContinualLearning/Memory.lean) |
| 学習した重みに残る情報 | [対称性と干渉](docs/theory/mechanisms.md) | [訂正の順序](docs/theory/order.md) · [情報の読み出し](docs/theory/information.md) |
| 訂正を別の問いにも使える条件 | [二段の推論](docs/theory/composition.md) | [訂正後の推論](docs/theory/revision.md) · [自然文での転移](docs/theory/transfer_policy.md) · [共同学習を教師にする限界](docs/theory/trajectory.md) |

## 記憶量に関する主定理

$n$ 個の言語の間で、有限群の相対変換を二期に分けて観測する。各期の関係グラフは独立で、辺確率をそれぞれ $a/(n-1)$ と $b/(n-1)$ とする。前半から後半へ渡す状態の大きさだけを制限し、異なる二言語間の変換を一様な質問で評価する。

- $0\le a\le1$、$b\ge0$ なら、渡せる状態が $o(n\log n)$ ビットのとき、最適正答率は後半だけから得られる正答率と同じ極限を持つ。
- さらに $a>0$、$a+b>1$ なら、全情報を利用したときの改善幅のうち、任意の固定割合を得るための最小記憶量は $\Theta(n\log n)$ ビットである。

これは固定した有限群と上記の観測モデルに対する定理である。言語モデル一般のパラメータ数への換算、前半がすでに超臨界の場合、[任意の圧縮率に対する最適精度](docs/graph_frontier.md)には、それぞれ別の検証が必要になる。

## 形式証明を検査する

Git、Bash、[elan](https://github.com/leanprover/elan) が使える環境で実行する。初回は Lean と Mathlib の取得にネットワーク接続を使う。

```bash
git clone https://github.com/tamoharu/continual-learning-theory.git
cd continual-learning-theory
./formal/check.sh
```

Lean 4.30.0 と Mathlib v4.30.0 を使用。スクリプトは全モジュールを警告もエラーとしてビルドし、非公開の補題を含めて公理依存を検査する。[検査手順](formal/README.md)に個別の確認方法を記載した。

## 読み方と範囲

[対応表](docs/theory/formal.md)にある命題ごとに、仮定と Lean で検査した範囲を示す。各ノートには検証途中の仮説や近似も含む。実験の集計値は仮説の根拠や反例を説明するために残した。訓練コード、生データ、学習済み重み、実行ログは収録していない。形式証明の検査はこれらに依存しない。
