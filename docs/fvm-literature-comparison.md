# FVM 文献比较（已核实）

> 8 篇起始文献的逐条核实结果（2026-12-13，联网核实：SIAM epubs / ScienceDirect / Wiley / dblp /
> Crossref / zbMATH）。用途：`docs/archive/hofvm2-design-study.md` §2 对标表的文献依据。
> 每篇给出：完整标题 / 作者 / 卷期页年 / DOI / 方法与主要定理 / 状态。

| # | 文献（完整题录） | 方法 | 状态 |
|---|---|---|---|
| 1 | Long Chen, "A New Class of High Order Finite Volume Methods for Second Order Elliptic Equations", *SIAM J. Numer. Anal.* **47**(6), 4021–4043 (2010), DOI 10.1137/080720164 | 高阶协调 FEM 与线性 FVM 结合，得三角/矩形网格上局部守恒高阶格式；证最优阶 H¹/L² 收敛 | ✅ VERIFIED |
| 2 | Daniele A. Di Pietro, Alexandre Ern, "Hybrid high-order methods for variable-diffusion problems on general meshes", *C. R. Math. Acad. Sci. Paris* **353**(1), 31–34 (2015), DOI 10.1016/j.crma.2014.10.013 | HHO 框架公告；面 + 单元未知，任意阶、一般网格变系数扩散 | ✅ VERIFIED |
| 3 | Ruben Sevilla, Matteo Giacomini, Antonio Huerta, "A face-centred finite volume method for second-order elliptic problems", *Int. J. Numer. Methods Eng.* **115**(8), 986–1014 (2018), DOI 10.1002/nme.5833 | FCFV（常数阶 HDG 导出）；面未知，局部守恒、梯度超收敛 | ✅ VERIFIED |
| 4 | L. Beirão da Veiga, K. Lipnikov, G. Manzini, "Arbitrary-Order Nodal Mimetic Discretizations of Elliptic Problems on Polygonal Meshes", *SIAM J. Numer. Anal.* **49**(5), 1737–1760 (2011), DOI 10.1137/100807764 | 任意阶节点 mimetic（MFD）；DOF = Gauss–Lobatto 边节点值 + 内部矩；网格相关能量范数最优误差 | ✅ VERIFIED |
| 5 | Michael Plexousakis, Georgios E. Zouraris, "On the Construction and Analysis of High Order Locally Conservative Finite Volume-Type Methods for One-Dimensional Elliptic Problems", *SIAM J. Numer. Anal.* **42**(3), 1226–1260 (2004), DOI 10.1137/S0036142902406302 | 1D 高阶局部守恒 FV 型方法（分片 r≥2 连续多项式）；L²/H¹/L∞ 先验 + 超收敛 + 残差后验 | ✅ VERIFIED |
| 6 | Jiming Wu, Zhiming Gao, Zihuan Dai, "A stabilized linearity-preserving scheme for the heterogeneous and anisotropic diffusion problems on polygonal meshes", *J. Comput. Phys.* **231**(21), 7152–7169 (2012), DOI 10.1016/j.jcp.2012.06.042 | 稳定化线性保持单元中心格式，界面调和平均点；H¹ 稳定 + 一般多边形网格误差估计 | 🔧 标题更正（原文给的是转述标题） |
| 7 | Xavier Blanc, François Hermeline, Emmanuel Labourasse, Julie Patela, "Arbitrary order positivity preserving finite-volume schemes for 2D elliptic problems", *J. Comput. Phys.* **518**, Article 113325 (2024), DOI 10.1016/j.jcp.2024.113325 | 首个任意阶保正 FV 格式（畸变网格）；间断/张量扩散高阶精度 | 🔧 标题/范围更正 |
| 8 | Xiaoxin Wu, Yufeng Xu, Kejia Pan, "A quadratic finite volume element method for anisotropic diffusion problems on polygonal meshes", *J. Comput. Phys.* **562**, Article 115009 (2026), DOI 10.1016/j.jcp.2026.115009 | 二次 FV 单元法，富三次试空间 + 放松测试空间去除网格形状约束；一般多边形各向异性扩散高阶 | ✅ VERIFIED（**真实**，见下） |

## 关于 #8（此前标记「可疑」）

**该文献真实，勿删。** DOI 10.1016/j.jcp.2026.115009 已出现在 Crossref、dblp、ScienceDirect
（PII S0021999126003621），是 JCP vol. 562、article 115009（2026）的合法文章。之前「2026 DOI
可疑」的顾虑不成立；仅需把题录补全为完整标题 + 卷页。

## 对 hofvm2-design-study.md 的修正项（该文已归档至 docs/archive/）

- #6、#7 原为转述短标题，已换为完整标题；#7 的范围是「2D 椭圆」、作者姓 Patela（非 Patel）。
- 三处缺卷页已补：Chen 47(6):4021–4043；Di Pietro–Ern 353(1):31–34；Sevilla et al. 115(8):986–1014。
- 对标结论不变：HHO/HDG/FCFV/MFD 仍是最近邻，#8 的「二次 FV 单元法（富三次试空间）」是
  FVEM 族的最新点，与 Direction C（自适应恢复）的区分点在其「放松测试空间去除网格形状约束」。
