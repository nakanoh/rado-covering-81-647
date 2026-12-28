# Radó の被覆問題の下界 81/647

有限個の軸平行な閉正方形から、**辺や頂点でも接触しない**部分族を選びます。選択面積の和は、元の和集合のルベーグ面積の少なくとも $81/647$ 倍です。各正方形の辺長は任意の正の実数です。空の族と同じ正方形を複数回含む添字付きの族も扱います。

## 定理の範囲

名前空間は `RadoCoveringProblem` です。$F$ を有限添字集合、$S_i$ を正方形、$D=647/81$ とします。

| 定理 | 結論 |
| --- | --- |
| `covering_budget` | 互いに交わらない $T\subseteq F$ があり、$\lvert\bigcup_{i\in F} S_i\rvert\le D\sum_{i\in T}\lvert S_i\rvert$ |
| `unionArea_budget` | 元の `ENNReal` の測度でも同じ上界が成立 |
| `rado_covering_closed` | 閉集合の `Disjoint` と $81/647$ の面積保証を同時に満たす部分族が存在 |
| `maxDisjointArea_lower` | 原典の最大値にも任意面積で同じ下界が成立 |
| `rado_covering_problem_lower_bound` | $81/647\le\mathrm{radoConstant}$ |
| `relative_improvement` | $81/647=(1/8)(1+1/647)$ |

[原典の Lean ファイル](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/RadoCoveringProblem.lean) の `Square`、`Square.toSet`、`Square.area`、`Square.InteriorDisjoint`、`unionArea`、`maxDisjointArea`、`radoRatios`、`radoConstant` を同じ定義で収録しています。原典の `InteriorDisjoint` は交差の面積がゼロであることを要求します。ここでは閉集合の交差が空であることを先に証明し、その帰結として面積ゼロを得ます。面積 1 の族に適用し、上限と下限の順序性を使います。原典が問う定数の厳密値の決定は範囲外です。

## 証明の流れ

1. **正規化と除去条件**　最大の正方形を $[1,2]^2$ に移します。平行移動と正の一様拡大で交差関係が保存され、和集合と各正方形の面積が同じ率で変わることを示します。中央に交わる正方形族の和集合を $U$ とします。面積が $D$ 以下なら中央を選びます。
2. **四方向の欠損**　$|U|>D$ のとき、外枠 $[0,3]^2$ との隙間を左、右、下、上の順に $l,r,b,t$ とします。外接長方形の面積から各隙間は $17/50$ 以下です。横の切断位置を $1-r,2+l$、縦を $1-t,2+b$ として、九つの長方形で $U$ を覆います。切断線上を中央側で扱うので帯には狭義不等号を使えます。
3. **方向の選択**　帯ごとに両端の隙間を $17/50$ で切り詰めて $a,c$ とし、対面の隙間を $d$ とします。$s=a+c+d$ とおきます。九つの長方形の面積和を展開し、四隅で生じる差の二乗の非負性を用いると次の式を得ます。

$$
H(a,c,d)=s-s^2/2+d^2/2+ac,\qquad
9-|U|\geq\sum H+2(l+r)(b+t).
$$

四方向すべてで次の狭義不等式が失敗すると、右辺が $9-D$ 以上になります。したがって少なくとも一方向で成立します。

$$
H(a,c,d)<\frac{41}{162}-\frac{189}{50000}
+\frac32\max(3/50-d,0)^2+\frac9{100}\min(a,c).
$$

4. **三枚の取り出し**　この不等式から $s<3/10$ を得ると切り詰めは働きません。帯と交わる正方形の集合は有限なので、両端を実現する二枚を直接選べます。対面の端を実現する一枚を加えます。下の帯を例にとると、両端の二枚は横方向で離れ、対面の一枚は両方から縦方向で離れます。四方向は座標の交換と反転で統一します。
5. **拡大した和集合の評価**　選んだ三枚を各方向に 1 だけ拡大すれば、そのいずれかと交わる残りの正方形をすべて覆えます。各軸への射影は共通区間 $[1,2]$ を含みます。この区間から左右に出る長さを別々に扱い、交差では各長さが最小値になることを使います。包除原理で、辺長を $x_i$、その最小値を $m$ として次の上界を得ます。

$$
\left|\bigcup_i S_i^+\right|\leq\sum_i (x_i+2)^2-4-2m\leq D\sum_i x_i^2.
$$

後半は $x_1\ge1-a, x_2\ge1-c, x_3\ge1-d$ を使います。$s\le23/80$、それを超えて横の隙間が最大、対面の隙間が最大の三場合に分けます。後二者ではそれぞれ $57/5$ と $2(D-1)$ を乗数として平方完成します。凹二次式の区間評価には両端からの距離の積の非負性を使います。係数の計算はすべて有理数で行います。

6. **有限帰納法**　選んだ部分族と接触するものをすべて除き、残りに帰納法を適用します。除いた部分と残りの和集合の面積は劣加法性で比較します。選択面積は互いに素な添字集合にわたる和として加算できます。

## ファイル構成

| ファイル | 内容 |
| --- | --- |
| `Rado/Basic.lean`, `Rado/Measure/Area.lean` | 原典の定義、定数、長方形の面積 |
| `Rado/Geometry.lean`, `Rado/Normalize.lean` | 向き付き座標、有限極値、相似変換 |
| `Rado/Deficit.lean`, `Rado/Penalty.lean` | 九つの長方形と四方向の不等式 |
| `Rado/FinalInequality.lean` | $s$ の制限、平方完成、辺長の単調性 |
| `Rado/FourDirections.lean`, `Rado/EnlargedUnion.lean` | 閉正方形の分離、拡大和集合の面積 |
| `Rado/Selection.lean`, `Rado/Main.lean` | 一回の選択、有限帰納法、原典の下界 |
| `Rado.lean` | 公開定理の読み込みと公理依存の出力 |

## 数値比較

| 比較対象 | 下界の目安 |
| --- | ---: |
| [Bereg–Dumitrescu–Jiang](https://adriandumitrescu.org/rado.pdf) | $1/8.4797\ldots$ |
| 依頼時の比較値（Dall’Ara–Dumitrescu / Kravatskiy） | $1/8=0.125$ |
| 本形式化 | $81/647\approx0.1251931994$ |

$1/8$ との差は $1/5176$ で、相対増分は $1/647$（約 $0.15456$%）です。比較表は背景情報です。$1/8$ の著者帰属は依頼に基づいており、独立に確認できていません。証明はこれらの既存下界を仮定しません。新規性や最良記録については主張しません。

## 再現方法

Lean と Mathlib はともに v4.37.0 に固定しています。Mathlib のリビジョンは `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` です。別の形式化リポジトリや外部の計算証明書は不要です。初回は依存パッケージを取得できるネットワークと Lean のツールチェーンが必要です。

```sh
lake exe cache get Mathlib.MeasureTheory.Measure.Real Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum
lake --wfail build
lake build Challenge
lake env lean Rado.lean
LEAN_NUM_THREADS=1 lake env bash verification/replay.sh
```

[CI](.github/workflows/ci.yml) では、一覧自身を除く全追跡ファイルを `sha256sum --check --strict SHA256SUMS` で照合します。`python3 verification/check_sources.py` で提出形式と追跡ファイルを検査します。再検査スクリプトでは `leanchecker` の出力と追跡対象の Lean 全14本を突き合わせます。

別の Linux ジョブでクリーンなチェックアウトから同じ Mathlib の依存モジュールを取得し、標準の Bubblewrap サンドボックスで `lake comparator --json` を実行します。[comparator.json](comparator.json) の4定理を [Challenge.lean](Challenge.lean) の宣言と比較します。証明のプレースホルダーは比較用の宣言だけにあり、[Solution.lean](Solution.lean) は `Rado.Main` の証明を使います。

## 初回の検証記録

以下は比較用の2モジュールを追加する前の記録です。現行コミットの全検査は [GitHub Actions](https://github.com/nakanoh/rado-covering-81-647/actions/workflows/ci.yml) で確認できます。

Lean v4.37.0 で測度論を含む Mathlib のビルド済みキャッシュを利用できたため、この組み合わせを採用しました。本プロジェクトのビルド出力がない作業ディレクトリで、依存パッケージのローカルキャッシュを指定して検証しました。配布物には標準の依存先と固定リビジョンを記録し、環境固有の指定とキャッシュを除いています。

| 検証 | 結果 | 記録 |
| --- | --- | --- |
| クリーンビルド | Lean 12ファイル、エラー0件、警告0件 | [build.log](verification/build.log) |
| 公理依存 | 6定理のすべてで `propext`, `Classical.choice`, `Quot.sound` のみ | [axioms.txt](verification/axioms.txt) |
| カーネルによる再検査 | 定義または証明を含む全11モジュールが合格 | [leanchecker.log](verification/leanchecker.log) |
| ソース検査 | 全12ファイルで指定の禁止トークン0件 | [source-scan.txt](verification/source-scan.txt) |
| 原典との照合 | 分類属性と外側の空白を除き、定義群から面積補題までバイト一致 | [definitions.txt](verification/definitions.txt) |

`leanchecker` は全モジュールを並列に処理する実行が終了コード137で停止したため、[replay.sh](verification/replay.sh) で個別に実行しました。集約用の `Rado.lean` は新しい宣言を含みません。そこでの公理出力を単独でも取得し、ビルド時の出力と照合しました。

## ライセンス

Apache License 2.0。原典由来の箇所と変更内容は `NOTICE` に記載しています。
