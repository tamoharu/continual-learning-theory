# Lean で検査した命題と、残っている仮定

[総目次](README.md) ／ [再検査の手順](../../formal/README.md) ／ [公理の監査](../../formal/Audit.lean)

2026-12-13 UTC、既存の導出を事後に形式化した記録。44 モジュール、手書きの定理・補題 285 件。自動生成した等式補題を含む公開定理は 348 件。非公開の補題も含め全 770 宣言の公理依存を検査し、標準の propext、Classical.choice、Quot.sound 以外への依存はなかった。

表の定理名は各リンクのファイル内にある。**検査済みの範囲は明記した命題に限る。** 実験コード、学習済みの値、証明で仮定した分布が現実に成り立つかは別に検証する。

## 履歴を識別するための情報

| 原稿 | Lean | 何を検査したか |
|---|---|---|
| [T1 履歴の同値類](state.md) | [History](../../formal/ContinualLearning/History.lean) の collision、pairBound、rightCongruence、sequential | 同じ符号で完全再現できる履歴は将来応答も同じ。異なる二正答に対し決定的な共通出力で正解できるのは高々一つ。未来列の連結と状態遷移の整合性 |
| [T1 状態数](state.md) | [Capacity](../../formal/ContinualLearning/Capacity.lean) の exactBits、classStep | 有限非空な類集合と各類の代表があり、同じ類であることと全未来の一致が同値なら、固定長 $B$ ビットで完全再現できる必要十分条件は $\lceil\log_2 K\rceil\le B$。全履歴で類を定めたときは類番号から逐次更新できる |
| [T1 二次損失](information.md) | [Update](../../formal/ContinualLearning/Update.lean) の jointMinimum、worstError | $a>0$ の共同損失の最小点 $a/(a+1)$ と、二つの目標 0.5、0.9 に対する最悪絶対誤差の下限 0.2 |
| [T2 訂正の順序](order.md) | [History](../../formal/ContinualLearning/History.lean) の orderCollision | 零初期値、加算の左単位元と可換性、丸めの冪等性のもとで、二件を入れ替えても共通の後続処理後に状態が一致。特定 GPU の丸め仕様までは仮定に含めない |
| [証拠の強さ](../dispatch_math.md) | [History](../../formal/ContinualLearning/History.lean) の fourBitsSuffice、sixteenDistinct と [Capacity](../../formal/ContinualLearning/Capacity.lean) の fourBitsNecessary | 1～31 の単一強度と 2～30 の閾値で同点を除外。隣接値の符号化と奇数 16 個の識別から 4 ビットが必要十分 |
| [T10 二段の推論](composition.md) | [Counting](../../formal/ContinualLearning/Counting.lean) の hiddenPerm、onlyFirst、onlySecond | 片方の置換と予測を固定し、もう一方の全置換を一様に数えると正解数の $k$ 倍が置換総数。$k=8$ で 12.5%。隠れた置換が文面などから漏れない条件 |

## 線形更新と二値課題

| 原稿 | Lean | 何を検査したか |
|---|---|---|
| [追加と訂正](../rank.md) | [Update](../../formal/ContinualLearning/Update.lean) の putCorrect、putKeeps、incompatibleCorrection | 一般の体で正規化した線形汎関数によるランク 1 更新。二次元の訂正反例では正規化前の $e_1+e_2$ を使う。最小ノルム性は対象外 |
| [逐次射影](../field_math.md) | [Update](../../formal/ContinualLearning/Update.lean) の extendKernel、stillProjection、preservePast | ピボットが 1 なら更新後の核は旧核に新入力を加えた空間。射影の冪等性と旧核上の予測を維持。二元体上では減算が加算に等しい |
| [二値の最適性](../parity.md) | [Binary](../../formal/ContinualLearning/Binary.lean) の separator、appendIndependent、completions（同値写像）、outside、rankCount、rankUpper | 観測空間を消す線形汎関数と整合する全解の対応を構成。空間外の答えの等分性、任意の予測に対する正答数の上界と達成を証明 |
| [置換で欠ける自由度](../map_math.md) | [Maps](../../formal/ContinualLearning/Maps.lean) の dimension、defectRange、permInvisible | 行和を 1 に固定した実行列で、列和のずれの像は総和ゼロの $n-1$ 次元空間。置換ならずれはゼロ。置換のアフィン包全体の等式は未検査 |

二値の証明では、観測空間の次元を $r$、全空間の次元を $n$、整合解の個数を $M$ とする。各入力で予測と基準解との差を任意に選び、全入力と全整合解の組を数える。正解数 $N$ に対し $2N\le(2^n+2^r)M$、観測空間で一致する予測なら等号。従って一様な条件下での最適率は $(1+2^{r-n})/2$。この計数と、探索した特定の更新器が全次元でその条件を満たすことは別の命題である。

## 人工言語の記憶容量

| 原稿 | Lean | 何を検査したか |
|---|---|---|
| [群同期](../percolation.md) | [Graph](../../formal/ContinualLearning/Graph.lean) の connected、undo、disconnected | 辺上の相対変換が同じなら経路の両端でも同じ。別成分では整合する割当ての集合を全単射で並べ替え、各相対変換の個数が全体の $1/g$ となる。群の可換性は不要 |
| [相転移条件、第8節](../graph_frontier.md) | [Threshold](../../formal/ContinualLearning/Threshold.lean) の threshold | 有限非空の台、正の重みで和 1、$t_i=bk_i>0$ の場合、$x=1-\sum_i v_i e^{-t_i x}$ が $(0,1]$ に解を持つことと $\sum_i v_it_i>1$ が同値。等号で正の解は存在しない |
| [記憶量の命題 1、第1～4節](memory_lean.md) | [Memory](../../formal/ContinualLearning/Memory.lean) の lowerBound、smallMemory、fullLimit、minimumBounds、memoryTheta、sparseMemoryTheta | 固定有限群、独立な二期の関係グラフ、$0\le a\le1,\ b\ge0$。$o(n\log n)$ ビットでの最適正答率の極限と全情報の極限を導出。極限差が正なら、その任意の固定割合の獲得に必要な最小ビット数は $\Theta(n\log n)$ |
| [有限サイズの上界](../graph_bits.md) | [Types](../../formal/ContinualLearning/Types.lean) の manuscriptBound、[Bound](../../formal/ContinualLearning/Bound.lean) の finiteBound、[Unseen](../../formal/ContinualLearning/Unseen.lean) の unseenUniform | 原稿の任意の $m,K\ge1$ に対する上界、漸近証明に使う別の上界、両期間で未提示の対に限ったときの一様に消える誤差 |
| [連結確率の極限](../percolation.md) | [LinkLimit](../../formal/ContinualLearning/LinkLimit.lean) の linkLimit、[FixedPoint](../../formal/ContinualLearning/FixedPoint.lean) の existsMaximal、supercritical_iff | 独立辺グラフで $(n-1)p_n\to t\ge0$ のとき、一様に選んだ異なる二頂点の連結確率は $\rho(t)^2$ に収束。最大解が正となるのは $t>1$ の場合 |

[記憶量の証明の読み方](memory_lean.md)に、条件付き情報量、再標本化、交換可能性、成分ごとの予測上界、ランダムグラフ極限、達成法の対応をまとめた。**未検査の範囲**には、前半が超臨界の[命題 2](../graph_bits.md)、辺集合の順位による先頭係数 $a/2$、[一般の圧縮率と最適精度](../graph_frontier.md) の曲線、$\beta_{\rm full}$ と無限の台に対する相転移条件が残る。

## 実機に関する数学的条件

以下は [Real.lean](../../formal/ContinualLearning/Real.lean) に収録した。

| 原稿 | 定理 | 何を検査したか |
|---|---|---|
| [FFN の対称性](../symmetry_protocol.md) | ffnInvariant | 固定ゲートで各チャネルに非零倍率と逆倍率をかけたとき、有限和で表した出力の各座標が不変。実数演算に限定 |
| [T3 干渉](interference.md) | mixtureBound、invisibleDirection | 非負損失の混合平均による上界と、参照側でゼロかつ評価側で正の方向がある場合の一様上界の不可能性。KL の二次近似は対象外 |
| [T5 変更か保持か](locality.md) | bestRisk、tvNecessary | 有限観測、等事前確率で最小誤り率 $(1-\mathrm{TV})/2$ の下界と達成。平均誤り率 10% 以下には $\mathrm{TV}\ge0.8$ が必要 |
| [T9 発散と安定性](neurons.md) | fourthPowerSeparation、convexBound、boundedStream | 反応の和が同じ例で四乗和は 8 倍。零初期値、入力ノルム 1 以下、$\alpha\in[0,1],\beta\in[0,2]$ で $w'=(1-\alpha)w+\alpha\beta x$ なら、任意の更新回数でノルムは 2 以下。実数ノルム空間での結果で精度は保証しない |

この表にない導出、特に連続分布、T4・T6～T8 のモーメント計算、量子化誤差の評価、全数検査プログラムと Lean の対応は未検査。

---

[理論ノートの総目次](README.md) · [資料目録](catalog.md)
