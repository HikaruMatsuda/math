# ヘッケ型アイゼンシュタイン級数の零点

**奇数レベルで予想された位置から外れる有限集積点があるのは、ちょうどレベルが 7 以上のときです。** この同値性は `Hecke.counterexample_iff` で検証できます。全定理と証明を [Hecke.lean](Hecke.lean) にまとめました。

対象は Carrillo Santana, Cornelissen, Ringeling, [Geodesic clustering of zeros of Eisenstein series for congruence groups](https://arxiv.org/abs/2509.16108v3) の式 (2.1) と §9 (vi) です。§9 (vi) の数値実験に基づく候補を `Hecke.proposed` で定義しています。

## 検証方法

Lean 4.24.0 と Mathlib v4.24.0 を使用します。Mathlib のコミットは `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` です。依存関係は `lake-manifest.json` に固定してあります。

Elan と Git が利用できる環境で、展開したプロジェクトのディレクトリから次を実行します。初回は依存関係のダウンロードにネットワークを使います。

```sh
lake exe cache get
lake build Hecke
lake env lean Audit.lean
```

キャッシュの取得はビルド時間を短縮するための任意の手順です。Mathlib の標準のキャッシュが使えない環境では `USE_FRO_CACHE=1 lake exe cache get` でも取得できます。必要な Mathlib モジュールだけを指定する場合は、POSIX シェルで `lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' Hecke.lean)` を使えます。

`lake env lean -j2 Hecke.lean` でソースを先頭から直接検査することもできます。検証記録は [verification.txt](verification.txt) にあります。ソース末尾の `#print axioms` は主要17定理の依存公理を表示します。結果はすべて Lean 標準の `propext`、`Classical.choice`、`Quot.sound` だけです。

## 何を証明したか

正の整数レベル $N$ と整数 $A,B$ を固定し、原点を除いた剰余類全体で

$$G_{k,N}^{A,B}(z)=\sum_{(m,n)\equiv(A,B)\,\mathrm{mod}\, N}'\frac{1}{(mz+n)^k}$$

を考えます。級数の定義は `G`、収束して和がゼロになるという命題は `IsZero` です。`HasSum` により収束まで主張するため、発散級数に対する Lean の総和の規約に依存しません。`G_regular` は上半平面で重さが 4 以上のとき、両者が与える零点が一致することを証明します。

| 定理（すべて名前空間 Hecke） | 結論 |
|---|---|
| `counterexample_iff` | 奇数レベルで単位円と $|\Re z|=1/(2j)$（$1\le j\le (N-1)/2$）の外に有限集積点があることと $N\ge7$ が同値。 |
| `levelSeven` | $(N,A,B)=(7,3,2)$ では $p=(2+6i)/5$ から距離 $C/k$ 以内に、すべての十分大きい偶数重さで実際の零点がある。 |
| `oddArc` | 奇数 $N\ge7$、ラベル $((N-1)/2,2)$ で、$|p|^2=4\Re p$、$1/4<\Re p<1/2$、$\Im p>0$ を満たす各点に同じ評価が成り立つ。定数と重さの閾値は点とレベルに依存する。 |
| `small`, `oneLocus` | レベル 1、3、5 の有限集積点は予想の候補に入る。 |
| `four`, `zeroLabelTie` | 非零ラベルの最短分母は高々四つの候補から選べる。零ラベルで符号の違いを除いた同率最短があるのは単位円上。 |
| `classCriterion` | 一つのラベルを固定したとき、上半平面の各点で最短項の競合から零点の接近を判定できる。 |
| `limit_iff`, `finiteLimit` | 閉基本領域で全ラベルを合わせた有限位置の極限と、コンパクト集合上での双方向の一様近似。 |
| `levelOneLimit` | レベル 1 では通常のハウスドルフ極限は基本領域下端の単位円弧。 |
| `boundedHeight`, `escapeAll` | 各十分大きい偶数重さで零点の高さは有界。レベル 2 以上では任意の固定高度を、十分大きいすべての偶数重さで超える。 |
| `noEuclideanLimit` | レベル 2 以上ではユークリッド距離に関するハウスドルフ極限は存在しない。無限大も表せる `EMetric.hausdorffEdist` を使用。 |
| `sphericalLimit` | レベル 2 以上では、有限位置の極限に無限遠点を加えた集合への球面上の収束。弦距離で両向きの近似と無限遠点への近似を明示。 |

## 証明の読み方

`Tie` は同一ラベルで符号だけの違いを除いた二つ以上の最短分母が存在する条件です。二項が最短の点では、分母の比を局所座標にして単位円上の $k$ 乗根の近くを拡大します。`perturbZero` は逆数に最大絶対値の原理を適用して零点の存在を示します。三項以上が同時に最短になる点では、`nearbyPair` が近くの二項競合点を与えます。一般の多重競合点については局所収束を示しています。距離 $O(1/k)$ の定量評価は二項が最短の点で証明しています。

## 範囲

全体の極限定理は **閉基本領域** $\Im z>0,\ |\Re z|\le1/2,\ |z|\ge1$ と、全剰余類の和集合についてのものです。反例の零点はその内部にあります。研究ノートで扱った半開基本領域の除外辺の議論、原始ラベルだけを集めた全体の極限定理、最高点の高さの精密な漸近式は今回の形式化に含まれません。Lean の検証が対象にするのは記載した定義からの論理的帰結です。文献上の新規性や優先権は別途確認が必要です。
