# Lean ML-KEM NTT · ML-KEM 数论变换

验证 ML-KEM 可移植实现与 AVX2 实现模型的多项式乘法，检查公开字节如何交付给调用方。

[English](../README.md) · [向量读写手册](vectored.md) · [公钥字节](public-key.md) · [Hexagon 论文](https://hexagonmath.org/2612.12391v1) · [BibTeX](#引用) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **重试时缓冲区起点提前了一个字节。802 个字节全部读回，其中 27 个与原帧不符。**

一次 `pwritev` 短写后，应用找对了文件偏移，却选错了缓冲区切片。用这两份 Linux 记录，
可以把写入内容和 `preadv` 读回结果分别与 [ML-KEM 公开字节](../examples/encoding2.json)组成的原帧逐字节比对。

## 读写计数相同，为什么文件仍错了 27 个字节？

装好 Lean 4.35.0、Lake 和 Python 3.10 或更新版本后，在仓库根目录运行
[离线检查器](../scripts/vectored.py)。复验归档调用记录只用 Python 标准库，无需编译 Rust。

```sh
lake build MlKem.Vectored
python3 -S scripts/vectored.py examples/vectored/body.json

# 反例，预期退出码 1
python3 -S scripts/vectored.py examples/vectored/retry.json
```

应用在 800 字节的载荷前加上两字节的大端长度头。
两次运行的 `writeCounts` 都是 `[743, 59]`，`readCounts` 都是 `[1, 410, 391, 0]`。
最后一次读取确认文件已到末尾。

| Linux 记录 | 重试时的首个切片 | 文件首处差异 | `fileDifferences` | 退出码 |
| --- | --- | --- | ---: | ---: |
| [正确续写](../examples/vectored/body.json) | `view[229:256]` | 无 | 0 | 0 |
| [提前一字节](../examples/vectored/retry.json) | `view[228:255]` | 偏移 743，应为 174，实为 129 | 27 | 1 |

输出中的 `write_bytes` 指向 `call=1`，即**第二次写入**。
前 743 字节包括长度头、两个完整的 256 字节缓冲区，以及下一个缓冲区的前 229 字节。
重试时文件偏移应为 743，缓冲区内的起始下标应为 229。[采集脚本注入的错误](../scripts/capture_vectored.py)
保留了切片原有的 27 字节长度，最后一个 32 字节缓冲区也没有改变。文件内容和 `preadv` 读回的 802 字节完全一致。

### 保存证书，再试一次帧头短写

```sh
lake build MlKem.Vectored
out=$(mktemp -d)
python3 -S scripts/vectored.py examples/vectored/body.json --write "$out/Frame.lean"
python3 -S scripts/vectored.py examples/vectored/body.json --verify "$out/Frame.lean"
python3 -S scripts/vectored.py examples/vectored/header.json
```

[帧头短写样例](../examples/vectored/header.json)把长度头的两个字节分两次写入，
`writeCounts` 为 `[1, 1185]`，检查通过。退出码 0 表示已证明传输无损，1 表示已证明违反传输约定。
对于提前一字节的重试，`VectoredReplay.sameCopies` 证明实际写入的字节、文件内容和读回结果一致，
`changedRead` 证明偏移 743 处读回的字节与原帧不同。退出码 2 表示输入格式、证书匹配、文件或工具错误。

[Lean 定理](../MlKem/Vectored.lean)证明通过检查的记录按序覆盖每个位置，断点落在向量内部时前缀也一致。
它还核对未用读缓冲区的标记字节终值，并证明解帧会保留任意后续字节。
模型只覆盖单个普通文件上按顺序执行且成功的调用，信任采集和 JSON 解码。
证明仅核对原始字节，不覆盖 Linux 实现或载荷含义。

[复采、输入限制与拒绝证书](vectored.md) ·
[Linux 采集脚本](../scripts/capture_vectored.py) · [离线测试](../tests/vectored.py)

## 核验最后一步公钥编码

把两个任意的 256 项多项式送进 NTT，做基乘，再逆变换。项目证明了最终
每个 16 位字都等于模 3329、模 $X^{256}+1$ 的朴素卷积结果。便携版和
AVX2 版各有一条端到端定理。

项目还核对公钥序列化结果，可用 RustCrypto 的公开字节记录复验。

[三份公开记录](../examples)把编码前每行 256 个系数与真实 RustCrypto 公钥字节配对。
[采集脚本](../scripts/public_rows.py)先由不读取预期答案的 Lean 算术模型输出各行，再单独把 Rust 输出与公开 ACVP 样本对照。运行 `python3 scripts/keys.py` 和 `python3 scripts/public_rows.py` 可复现采集，也可以离线复验归档记录。

```sh
lake build
out=$(mktemp -d)
python3 scripts/encoding.py examples/encoding2.json --write "$out/Bytes.lean"
python3 scripts/encoding.py examples/encoding2.json --verify "$out/Bytes.lean"
python3 scripts/encoding.py examples/changed-tail.json  # exit 1
```

[打包定理](../MlKem/Object/PackingReplay.lean)对秩 2、3、4 和任意填充字节，证明两版编译后编码循环的模型满足同一字节规格。内核核对整串相等时退出 0，证明首处差异和两版均不匹配时退出 1，格式、工具或证书错误时退出 2。改变 800 字节样例的最后一个后缀字节，首个差异在下标 799。

[验证脚本](../scripts/encoding.py)逐字节比对含输入 SHA-256 的证书，只运行自行重建的 Lean 源码。证书核对给定的公开系数行、32 字节后缀及输出。输入来源、JSON 解析、源码提取、采样和实际执行均在证明范围外。只使用公开测试记录。

## 先跑一个能区分测试与证明的实验

在仓库根目录运行 `lake exe witness`。程序把**测试副本**中逆变换第一张短层表
的首项从 1628 改成 1629，保留配套常数。两份计算在全部 256 个单位向量上
结果相同。把输入换成 $161X^2$，第 2 项从 1617 变成 1591，共有 64 项变化。
这是一项人为构造的回归测试。

[查看 64 个差异位置](witness.svg) · [阅读目标代码证明](object.md)

原因在有符号乘法的高 16 位。差分操作数取 −1、0、1 时，两种乘数的高半字
完全相同。[Lean 证明](../MlKem/Object/Witness.lean)了第一次产生差异的非负操作数
是 161。

仅凭某个乘法的高半字不同，还不能断定差异会传到最终结果。
[`edit_core`](../MlKem/Object/Edited.lean) 为修改后的程序重新建立了覆盖所有
输入的证书。`units` 证明全部单位输入的完整输出向量保持不变。
[`separates`](../MlKem/Object/Separation.lean) 则证明输入 $161X^2$ 后，
不同的位置恰好是 $2,6,10,\ldots,254$。这两条结论直接比较两份解码程序的结果。
用基向量相等推断任意输入相等，还需要证明修改后的程序具有线性。

## 从目标文件读到多项式等式

[目标文件证明](../MlKem/Object/Refinement.lean)使用未插桩的 `ml-kem 0.3.8`，
由 Rust 1.94.0 在固定配置下生成。主定理的左边执行五段已解码的算术代码，合计
**8,044 字节、1,363 条静态指令**。右边是独立的带回卷变号的朴素卷积。

| 代码段 | 证明内容 |
| --- | --- |
| [AVX2 正变换、逆变换](../MlKem/Object/Certificate.lean) | 各含七层，合计 512 个输出位置。系数保留为变量，临时寄存器初值也可任意取值。 |
| [SSE2 符号修正](../MlKem/Object/Canonical.lean) | 对 256 个字逐项验证符号掩码、按位与和加法。最后八个字用了不同的操作数顺序。 |
| [右操作数预处理](../MlKem/Object/Prepare.lean) | 从字节重排中恢复奇偶分量，验证三组共 384 个字及实际引用的表。 |
| [乘加与约减](../MlKem/Object/Mac.lean) | 先证明单次更新对任意累加器成立，再用循环不变量组合任意长度列表。解释为模域内积时，最多四对输入的限制来自 32 位累加器界。 |

[独立访问检查](../MlKem/Object/Access.lean)核对模型中的读取范围、输入和之前的写入。
[字节级内积定理](../MlKem/Object/Window.lean)用两个字节数组表示乘加循环的输入。
只要切片有效，起始下标可以非零，两个区域可按任一顺序放置。[指针证明](../MlKem/Object/Cursor.lean)
解释了左侧每项 512 字节、右侧每项 768 字节的地址变化。右指针指向第三组数据，
前两组的偏移是 −512 和 −256。归纳证明覆盖空切片，并得到与列表折叠完全相同的寄存器状态。

可以运行 `lake build MlKem.Object.Window` 和 `lake env lean --run tests/Window.lean`。
[回归测试](../tests/Window.lean)把 512 改为 514。只算一对时结果正确，第二对才暴露偏差。
136 条乘加与内积记录还会在起点为 3、其余内存非零的条件下复查字节读取路径。

## 变换的结果真的交还给调用者了吗？

正变换把 512 字节的输入复制到栈底，逆变换的目标却是栈底加 96。
[回归测试](../tests/Frame.lean)只修改逆变换的拷贝偏移，所有算术指令仍相同，
最终输出却变了。

[Frame.correct](../MlKem/Object/Frame.lean) 证明在满足调用前提时，两次 512 字节
拷贝、变换和符号修正结束后，目的缓冲区里是预期的 256 个字。RBP、R14、RBX
恢复原值，返回地址、栈指针和返回指针满足约定。目的缓冲区与预留栈区以外的
每个字节都保持原值，输入也在其中。`Frame.product_correct` 把两次正变换调用、
乘法算术段和一次逆变换调用接到同一个卷积等式。

[调用前提](calls.md)要求有足够栈空间，源、目标与栈区分离。程序可以使用未对齐的
输入和输出。[布局证明](../MlKem/Object/FrameLayout.lean)检查了 64 位对齐掩码、
拷贝区间和临时存储。外部 `memcpy` 依赖契约。仍须信任 ELF 提取、指令语义、
寄存器角色和迭代器头部字段。全局内存、完整 ABI、运行时分派与链接、编译器
正确性、计时和完整 KEM 均不在证明内。[构建说明](object.md)给出了逐项对应。

**只核对代码哈希够吗？** 有个[反向测试](../tests/elf.py)把一处常量引用移到下一个
合法的半字地址。指令字节完全相同，实际取到的值却变了。
[第二套 Rust 读取器](../audit/src/main.rs)直接打开原始归档，按函数符号独立反汇编，
对照 [Lean 导出的值](../tests/Rows.lean)，把差异定位在正变换的 `+0x2c`。
计入公钥路径额外的向量加法后，六个区间共 9,033 字节、1,524 条静态指令。
加上正逆变换和符号修正的入口与出口，归档核对范围共 **9,223 字节、1,576 条指令**。
读取器核对了 7 个条件跳转目标、6 个调用目标、84 处数据重定位和 2,379 个
被引用的 16 位字，重复引用分别计数。测试把 `memcpy` 的重定位换成符号修正，
指令本身没有变化，读取器在 `+0x1d` 检出目标不同。
两套读取器共用编译产物和区间选择，提取过程本身仍在内核证明之外。

建议从 [Source.Refinement](../MlKem/Source/Refinement.lean) 里的
`product_correct` 和 `Simd.product_correct` 读起。等式左边执行定长字
运算，右边的 [schoolbook_coeff](../MlKem/Product.lean) 给出独立定义。
两边都量化到任意合法输入。

[内积定理](../MlKem/Dot.lean)再前进一步。把最多四对多项式各自送进正变换，
在变换域累加，最后只做一次逆变换。两个后端的结果都等于各对朴素卷积的和。
`ntt_dot` 对任意长度成立。四对的限制来自 32 位累加器的范围证明。
例如，四组 $X^{255}X$ 的和是 $-4$，常数项的标准表示为 3325。

## 公钥字节如何验证

[公钥定理](../MlKem/PublicKey.lean)从采样后的矩阵、两个系数向量和 32 字节的
ρ 开始。矩阵已经在变换域，只有向量需要做正变换。逐行乘加后，
[第六个区间](../MlKem/Object/Addition.lean)加上误差，再用符号修正和
[12 位编码](../MlKem/Encode12.lean)得到公钥。数学规格先对矩阵元素做逆变换，
用带回卷变号的朴素卷积求内积，叠加误差，最后直接求值。两条路径对
三个参数集的任意合法输入等价。

[链接后编码证明](../MlKem/Object/Key.lean)还覆盖三种参数集的九个打包循环和
三段 ρ 拷贝。每个循环按 8 字节读取、6 字节写入，共 64 次。编译器直接从
第二个系数提取第三个输出字节。[单组等价定理](../MlKem/Object/Encoder.lean)
对任意两个 16 位输入证明它与手写的 128 位模型一致。

[Client.publicBytes_correct](../MlKem/Object/Client.lean) 把正变换调用、字节寻址的
逐行乘加、加法和打包整合为一条可执行路径，证明所有步骤都成功，最终每个字节
都等于规格。三段各自有内存模型，段间的数据搬运由 Lean 提供。公开样本使用非零
临时内存、未对齐的源和目的缓冲区，以及从下标 3 开始的迭代器。

`python3 tests/linked.py` 核对实际运行样本的可执行文件，合计 **7,255 字节、
1,257 条指令**，含 3 个调用目标。其中正变换和符号修正的入口、出口与五个算术区间
和归档覆盖范围重叠。代码里保留了某段指令，不能说明运行时一定选择该后端。
[区间表](public-key.md#inside-the-linked-client)列出了三种布局和每档的入口偏移。

`python3 scripts/keys.py --all` 对照 [NIST 的 75 组公开样本](public-key.md)，
覆盖 225 行、88,800 个公钥字节。未插桩 RustCrypto 读公开测试种子，
Lean 读由 Python 独立采样的数组。两端都不接收预期公钥。
[对照测试](../tests/key_controls.py)中，第 1 例转置矩阵后有 765 个字节改变，
单独修改 ρ 的末位只影响编号 799 的字节。哈希与采样在测试范围内，证明从采样后开始。

## 升级编译器，哪些证明还能用？

固定同一份 `Cargo.lock`、目标平台和构建选项，将 Rust 1.94.0 换成 1.95.0。
归档中核对的 1,576 条指令、引用的数据和调用目标全部一致。
旧版链接检查却在 `encode 495 missing text symbol` 停下。最小参数集的编码函数
从 495 字节变成 623 字节，三档共九个循环全部发生变化。

| 每行 256 个系数 | Rust 1.94.0 | Rust 1.95.0 |
|---|---:|---:|
| 每轮读取 / 写入 | 8 / 6 字节 | 16 / 12 字节 |
| 每行循环次数 | 64 | 32 |
| 九个循环和选定的准备指令 | 197 条 | 285 条 |
| 可执行文件内共核对 | 1,257 条 | 1,345 条 |

[逐轮等价证明](../MlKem/Object/SsePack.lean)让 SIMD 循环走一步，标量循环走两步。
输出偏移为 $12r$ 时，标量第一次比较的 $12r+6$ 不可能等于 384，第二次比较
的 $12r+12$ 与 SIMD 的停止条件相同。[整体编码定理](../MlKem/Object/Migration.lean)
适用于任意输入字节，甚至每个字都超过 4095 的情形。前面的多项式规格、变换、
乘加和调用契约都可以复用。

[迁移实验](migration.md)记录了各个区间、前提和反向测试。两份 Rust 可执行文件和
两条 Lean 路径核对同一组 75 例公开样本。检查点之间的代码仍须保持已设置的寄存器。
静态指令数量不能用来判断运行速度。

## 从第 37 号系数开始

在本地用浏览器打开 [通道查看器](trace/index.html)，无需编译或联网。
演示时可以先在仓库根目录运行 `python3 scripts/bundle.py`。
只需带上生成的 `.build/ntt-explorer.html`，即可在另一台电脑离线使用。

默认是第 0 号样例的逆变换第三层。第 37 号系数位于寄存器 R2 的通道 5。
AVX2 直接保留 −456 与 −1230 的和 −1686，便携版则约减为 1643。
两者恰好相差 3329。这一层有 61 处带符号值不同，全部 256 处都与
各自的 Lean 模型逐位相符。

[逐层证明](../MlKem/Source/Trace.lean) 使用的函数与查看器导出数据时
完全相同。正变换的两条路径在排齐下标后逐位相等。逆变换对任意合法输入、
任意层和任意通道都证明了差值是 3329 的倍数。选“全为 3328”的逆变换，
查看第一层第 0 号系数，两个结果 6656 和 −2 相差两个模数。

切换到第四层，观察集中约减如何影响下一层的输入。再切换到正变换，
在最后三层之间移动，同一系数会换到不同的寄存器或通道。
[数据说明](trace/README.md) 区分了实测轨迹、模型计算和独立规格。

## 三个值得复核的细节

1. **正确的排列**。正变换和逆变换可能共用一种错误排列，仍然能通过往返
   测试。[ntt_component](../MlKem/Evaluation.lean) 直接证明了全部 256
   个坐标与奇偶子多项式求值的对应，固定了根的次序和符号。
2. **有符号机器算术**。源码对负数使用算术右移。Lean 按照位向量解释，
   再证明与整数的向下取整除法一致。AVX2 逆变换只在短层结束时集中约减。
   [边界证明](../MlKem/AVX2/Transform.lean) 给出了前后三层和四层的严格
   上界 26,632 和 26,640。乘加路径另外证明最多四对输入的 32 位累加界。
3. **源码对应**。[生成文件](../MlKem/Source/Generated.lean) 保留两份
   固定版本 Rust 源码中的关键表达式，Lean 语法扩展解释这些片段。
   [提取器](../scripts/network.py) 还读取四个重排函数的调用顺序、各层
   宽度和旋转因子表参数。[对应定理](../MlKem/Source/Network.lean)
   同时约束每层快照和最终输出。[源码对照表](source.md) 列出了手写
   的指令语义、循环与表构造等边界。源码路径与目标文件路径的对应范围不同。
   项目不覆盖一般内存安全、NEON 或侧信道。

## 复现与定位

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-ml-kem-ntt)

```sh
scripts/check.sh --lean
rustup toolchain install 1.95.0 --profile minimal --no-self-update
scripts/check.sh --all
```

第一条使用 Lean 工具链和 Python 3.10 以上版本，检查证明、回归样例和公理依赖，并用独立的
Nanoda 内核重放关键结论。完整检查使用两版 Rust 和 GNU binutils，在重新编译目标文件、
核对指令及数据后重建源码片段并运行探针，
比较 759 条记录。其中 136 条同时核对变换域累加结果和系数域内积。
每个可用后端检查 1,053,696 个带符号的中间值。

例如，可以在完成构建后单独运行 `python3 tests/negative.py`。测试会改坏
一条指定的中间值，要求检查器指出样例、方向、层长和通道。AVX2 主机还会
核对短层在恢复系数顺序之前的寄存器布局，并用 1 到 256 的编号独立测量
四个重排函数的 1,024 个输出位置。

运行 `python3 tests/source.py --proof-tests` 可以重做十项源码变更测试。
其中五项在提取阶段被拒绝，另外五项分别在蝶形、乘加、重排位置、正变换
和逆变换的定理处失败。测试会先重新编译未经改动的对照组，再由共用库的
[`#crypto_reject`](../vendor/lean-crypto-tactics/CryptoAutomation/Negative.lean)
核对每一项失败的类别，并排除超时、编译错误和意外成功。

## 引用

Ce Shen，[《Reusing RustCrypto ML-KEM Proofs Across Compiler Builds with lean-ml-kem-ntt》](https://hexagonmath.org/2612.12391v1)，Hexagon，2026 年。

[PDF](https://hexagonmath.org/pdf/2612.12391v1) · [下载 BibTeX](https://hexagonmath.org/api/bibtex/2612.12391v1)

```bibtex
@misc{hexagon:2612.12391v1,
  title={{Reusing RustCrypto ML-KEM Proofs Across Compiler Builds
          with lean-ml-kem-ntt}},
  author={{Ce Shen}},
  key={hexagon:2612.12391v1},
  howpublished={Hexagon preprint hexagon:2612.12391v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12391v1}
}
```
