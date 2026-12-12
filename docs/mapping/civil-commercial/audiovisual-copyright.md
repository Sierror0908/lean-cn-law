## 视听作品整体归属与单独行权

[《中华人民共和国著作权法》第十七条](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html)（2020 年第三次修正，[修正决定](https://www.ncac.gov.cn/xxfb/ywxx/202011/t20201112_47358.html)自 2021 年 6 月 1 日起施行）。对应全国库 S004 的第十七条及 Norm 条目 `i_30` 至 `i_32`。深度证明见 `CnLaw/Semantics/CivilCommercial/IntellectualProperty/AudiovisualCopyright.lean`。

- 第一、二款。电影作品和电视剧作品的整体著作权由制作者享有。其他视听作品按明确约定确定归属，没有约定或约定不明确时归制作者（`producer_for_film_or_drama`、`other_fallback`）。`nonproducer_iff` 刻画整体归制作者以外主体的充要条件。当事人也可明确约定整体归制作者，因此不能从制作者享有著作权倒推没有约定。仅其他视听作品的约定情况尚未查明时，模型暂不输出权利人（`unresolved_iff`）。
- 第三款。`assess` 每次核验一个内含作品的一项权利。`separate_iff`、`negated_iff`、`pending_iff` 分别刻画单独行权依据成立、不成立和待查的条件。须由该作品作者主张，作品可以单独使用，且作者享有该项权利。任一条件已否定即不能据此款支持该主张，只有在没有任何条件被否定且至少一项待查时，才保留判断。`separate_invariant` 和 `agreement_and_separate` 证明整体归属变化不改变这一判断。

限已确定作品类别和制作者、适用该版本且排除另行转让的情形。剧本、音乐是例示。第十八、十九条涉及的职务或委托创作权属须另查。整体归属输出不处理第一款所列作者的署名权和依与制作者签订的合同获得报酬的权利，也不处理第二款规定的作者署名权和获得报酬的权利。
