# 記憶量の下限を Lean で確かめる

[総目次](README.md) ／ [数学的な導出](../graph_bits.md) ／ [形式証明の対応表](formal.md) ／ [再検査](../../formal/README.md)

2026-12-13 UTC、既存の理論の事後検査。対象は [記憶量の命題 1](../graph_bits.md) と第1～4節。以下の定理名には共通の名前空間 `ContinualLearning` が付く。

## 最終結果

前半と後半の辺確率を $a/(n-1), b/(n-1)$ とする。$\rho(t)$ は $x=1-\exp(-tx)$ の $[0,1]$ での最大解。$g$ は固定した有限群の位数で $g\ge2$ とし、$J(u)=1/g+(1-1/g)u$ と書く。$P_n(q)$ は前半から渡せる状態が高々 $2^q$ 通りのときの最適正答率、$P_n(*)$ は制限を外した値。

**$0\le a\le1,\ b\ge0$ の下で、$q_n=o(n\log n)$ なら、最適正答率は後半だけを使う場合と同じ極限を持つ。** 臨界点 $a=1$ も含む。

$$
\lim_{n\to\infty}P_n(q_n)=J(\rho(b)^2),\qquad
\lim_{n\to\infty}P_n(*)=J(\rho(a+b)^2).
$$

特に $a>0,\ a+b>1$ なら両者に正の差がある。$0<\theta\le1$ を固定し、次の正答率を実際に達成できる最小ビット数を $Q_n(\theta)$ とする。

$$
P_n(0)+\theta\big(P_n(*)-P_n(0)\big).
$$

このとき **$Q_n(\theta)=\Theta(n\log n)$**。比較には各 $n$ での実際の差を用いる。$\theta=1$ も含む。例えば $a=b=0.7$ なら後半単独は臨界点以下、合算は臨界点より上なのでこの結論が適用できる。$a+b\le1$ の場合は両極限が一致し、正の差を前提とする下限からは必要量を判断できない。

[Memory.lean](../../formal/ContinualLearning/Memory.lean) の定理は次の順で読むとよい。

| 定理 | 検査した内容 |
|---|---|
| ER.converse | 任意の有限標本空間と独立辺分布について、小さい記憶予算での正答率上界。符号器と復号器の選び方に一様 |
| ER.lowerBound | 任意の固定 $\varepsilon>0$ に対し、後半だけの極限を $\varepsilon$ 以上超える方式は、十分大きい $n$ で $q>c n\ln n$。$c>0$ は方式に依存しない |
| ER.baseline、ER.smallMemory | 前半を破棄する達成法と、小さい予算での上限値の収束 |
| ER.fullValue、ER.fullLimit | 全情報の上限を有限状態で達成でき、その極限は $J(\rho(a+b)^2)$。この2定理には $a\le1$ の制限がない |
| ER.strict_gain | $a>0,\ a+b>1$ なら極限の差が正 |
| ER.minimumBounds | 十分大きな各 $n$ で最小値を達成する方式が存在し、必要ビット数は下限と構成した方式のビット数の間に入る |
| ER.memoryTheta、ER.sparseMemoryTheta | 極限差が正の場合の厳密なオーダーと、$0<a\le1,\ b\ge0,\ a+b>1$ から直接使える形 |

## 入力と記憶の境界

[Task.lean](../../formal/ContinualLearning/Task.lean) の ER.success が採点を定義する。真の $H_i$ は独立一様。両期間とも、観測できるのはグラフと辺上の $H_iH_j^{-1}$ で、非辺の欄は単位元に統一する。符号器の入力は前半の観測表だけである。復号器には引き渡された状態、後半の観測表、異なる二頂点からなる順序付きの質問を与える。正解は相対変換全体の完全一致。全ての $H$ と質問を一様平均する。群の可換性を仮定しない。

[PredictionUnion.lean](../../formal/ContinualLearning/PredictionUnion.lean) の ER.coinLaw は無向辺ごとの独立なコインで分布を構成する。二期間のグラフは独立に引き、真の $H$ は共有する。ER.Law.union は和グラフの辺確率 $p_A+p_B-p_Ap_B$ を証明する。[Sparse.lean](../../formal/ContinualLearning/Sparse.lean) は固定 $a,b$ で十分大きい $n$ に対する辺確率の妥当性と平均次数の極限を与える。

ER.attainable は任意の有限状態集合と、観測から独立した有限乱数による戦略の混合を許す。混合の重みは任意の実確率でよい。履歴に依存する情報を復号器に渡す経路は状態だけである。ER.optimum と ER.unrestricted は達成可能な正答率集合の上限で定義した。確率空間の存在や上界を達成する復号器を公理として置いていない。

## 証明の流れ

1. [Gauge](../../formal/ContinualLearning/Gauge.lean) と [Bound](../../formal/ContinualLearning/Bound.lean) で $H_i=P_i Z_i^{-1}$ と置く。$Z_i$ は前半の同じ連結成分内で共通なので、前半の観測に現れない。群上の全単射で元の平均を保つ。ER.oneFutureOf では前半の符号と後半の予測が観測可能な値だけを使うことを観測表の等式から示した。
2. [Entropy](../../formal/ContinualLearning/Entropy.lean)、[Replicas](../../formal/ContinualLearning/Replicas.lean)、[Colours](../../formal/ContinualLearning/Colours.lean) で同じ履歴に対する $m$ 回の引き直しを構成する。Info.amplifier_info は条件付き独立性の下で状態による欠損の増加を $\min(q\ln 2,I(A;S\mid P))$ で抑える。主証明では $P$ ごとに Info.columnLoss を使う。$m$ 列を重ねたとき、$q\ln 2$ は一度だけ加算される。
3. [Names](../../formal/ContinualLearning/Names.lean) の ER.permAverage は独立辺分布が頂点の付け替えで変わらないことを示す。これを使い、成分に色を割り振った行列の分布の交換可能性を導く。符号器が頂点名を区別してもよい。欠損の評価は下記の二通りを検査した。
4. [Roots](../../formal/ContinualLearning/Roots.lean) と [Partition](../../formal/ContinualLearning/Partition.lean) で後半の成分を大きさ順に並べる。各成分の根への相対変換と根の値から全体を再構成できる。[PredictionEntropy](../../formal/ContinualLearning/PredictionEntropy.lean) の conditionalPinsker、totalDeficit と [PredictionPairs](../../formal/ContinualLearning/PredictionPairs.lean) の fixedBound が、根のエントロピー欠損を一様対の正答率上界に変換する。
5. [RandomGraphBridge](../../formal/ContinualLearning/RandomGraphBridge.lean) と [RandomGraphPairs](../../formal/ContinualLearning/RandomGraphPairs.lean) が、有限のグラフ探索と実際の成分サイズを結ぶ。[RandomGraphLimit](../../formal/ContinualLearning/RandomGraphLimit.lean) の ER.tight は $a=1$ でも一様頂点の成分サイズが確率的に有界であることを示す。ER.largePair は後半の二頂点がともに大きな成分に入る確率を抑える。[RandomGraphRate](../../formal/ContinualLearning/RandomGraphRate.lean) の ER.rate が任意の許容誤差から正の係数 $c$ を選ぶ。
6. [FixedPoint](../../formal/ContinualLearning/FixedPoint.lean) で最大解の存在と臨界条件を証明した。[RandomGraphUpper](../../formal/ContinualLearning/RandomGraphUpper.lean) の上界と [GiantLinks](../../formal/ContinualLearning/GiantLinks.lean) の下界から、[LinkLimit](../../formal/ContinualLearning/LinkLimit.lean) の ER.linkLimit が一様な異なる二頂点の連結確率の極限 $\rho(t)^2$ を与える。下界では [Giant](../../formal/ContinualLearning/Giant.lean) の ER.sizeExp と [GiantTilts](../../formal/ContinualLearning/GiantTilts.lean) で、一頂点の成分サイズ $L$ に対して $\mathbb E[(1+d e^{pL})^{n-L}]\le(1+d)^{n-1}$ を使う。巨大成分の極限を外から仮定しない。
7. [FullCode](../../formal/ContinualLearning/FullCode.lean) の ER.completeUpper、ER.completeLower、ER.emptyLower が全情報での上界と二つの達成法を与える。[PredictionCode](../../formal/ContinualLearning/PredictionCode.lean) の Packet は各頂点に成分の代表番号と代表への相対変換を一つずつ持つ。packetBits、packetBigO により $n(\lceil\log_2 n\rceil+\lceil\log_2 g\rceil)$ ビットで足りる。更新関数の存在証明であり、計算時間や実行可能な学習器の検証は含まない。

## 有限サイズの式と漸近証明の関係

Lean のエントロピーは自然対数単位。固定長 $q$ ビットの寄与は $q\ln 2$ となる。$m,K\ge1$、$k=g^m$、$L_A$ を一様頂点の前半の成分サイズ、$T_B(K)$ を後半の一様な異なる二頂点がともにサイズ $K$ 超の成分に属する確率とする。両頂点が別の成分にいる場合もこの確率に含める。

[Types.lean](../../formal/ContinualLearning/Types.lean) の **ER.manuscriptBound** は任意の $m,K$ について次の上界を与える。

$$
D=\frac{k\ln(n+1)+n\,\mathbb E[\ln(1+(k-1)L_A/n)]+q\ln 2}{m},
$$
$$
P_n(q)\le J(T_B(K))+(1-1/g)\frac{K-1}{n-1}
+\sqrt{\frac{K D}{n-1}}.
$$

定理の直接の対象は各符号器と復号器の正答率。混合に対しては ER.mix_bound で同じ上界を保つ。第3節の多項係数の評価は [Multinomial](../../formal/ContinualLearning/Multinomial.lean) の Info.typeBound、[Stabilizer](../../formal/ContinualLearning/Stabilizer.lean) の Info.exactMass と [JensenRows](../../formal/ContinualLearning/JensenRows.lean) の Info.row_jensen から導いた。

**漸近定理への経路**では $m=\lfloor\log_g n\rfloor+1$ と置き、$n\le k\le gn$ を使う。[Exchange](../../formal/ContinualLearning/Exchange.lean) の Info.orbitDeficit は各記号の出現回数から点確率を抑える。成分外の偶然の一致数の期待値は一頂点あたり高々1。前半の成分サイズを $L$ で打ち切ると、[Bound](../../formal/ContinualLearning/Bound.lean) の ER.finiteBound は上式の $D$ を次の量に取り替えて使える。

$$
D'=\frac{n(\ln g+L+2)+n\Pr(L_A>L)\ln n+q\ln 2}{m}.
$$

先に後半の $K$、次に前半の $L$ を十分大きく選べば、$q=o(n\ln n)$ で誤差を任意に小さくできる。平均成分サイズの一様有界性は使わない。この経路と原稿の有限式は ER.finiteOf を共有する。

## 適用範囲

[Unseen](../../formal/ContinualLearning/Unseen.lean) の ER.unseenBound は、両期間に直接提示されなかった対に条件付けたときの正答率の変化を $p_A+p_B-p_Ap_B$ 以下に抑える。未提示事象の確率が正のときの結果で、固定した $a,b$ では一様にゼロへ収束する。

今回の主定理は前半の平均次数が 1 以下の領域。前半が超臨界の[命題 2](../graph_bits.md)、辺集合を順位で符号化する上界の先頭係数 $a/2$、[固定した記憶率に対する最適曲線](../graph_frontier.md) と $\beta_{\rm full}$ は別の主張で、ここでは検査していない。順序や向きが隠れた情報を追加で漏らすモデル、連続乱数源の測度論的な定式化、実機の学習済み重みへの適用も範囲外である。

---

[理論ノートの総目次](README.md) · [資料目録](catalog.md)
