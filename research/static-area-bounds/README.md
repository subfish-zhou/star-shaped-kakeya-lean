# 星形 Kakeya 数值证书复核

本包对应静态平面问题。原论文在 main 分支形式化的全局下界为 1/10。本包的结果属于独立研究计算。几何论证见 proofs。这里给出可从原始输入运行的上界，采用单张价格表和初等初值。

## 全局下界

在 lower 目录执行 `python verify_proof.py endlo14669`。Python 3 和 NumPy 即可。程序从原始有理系数重新核算面积预算并检查所有参数矩形的连续覆盖，可能需要数十分钟。目标为 14669/100000。

## 全局上界

在 upper 目录执行 `c++ -O3 -std=c++17 -shared -fPIC exactpolicy.cpp -o libexactpolicy.so`，再执行 `python verify_upper.py`。需要 64 位 Python、NumPy 和支持 __int128 的 C++ 编译器。默认使用 3200 个半径网格间隔和 70400 个积分壳，得到 243914327 × 10⁻⁹。可用 `python verify_upper.py 40 160` 快速检查完整运行路径；粗网格给出较宽的上界。

## 反射轮廓与六段构造

在 profiles 目录执行 `python six_record_check.py`，可用 Python 标准库独立复核 0.261542802 上界。执行 `python check_lower.py pair1440.json` 可复核受限下界。执行 `python checkroof.py roofcuts_380_.1467.json` 和 `python roofintegral.py 16 roofcuts_380_.1467.json` 可按不同方法复核同一实体轮廓的上界。`check_abstract.py` 依据重排定理复核更细的受限上界。上述计算都不会访问网络。

在 upper 目录执行 `python verify_series.py` 可从单侧子问题的原始有理模型计算起始表，再依次核算 3 张完整针的价格表，得到全局上界 0.243652177。默认命令需要较多内存及计算时间。两种复核均应在全新的解压目录内执行。

## 精细上界的整条计算链

在 upper 目录运行以下命令。程序根据 proofs/price_tables 中的原始构造依赖按顺序重新计算。初期的旧层与原始数组逐项复核的日志在 proofs/test_portable_full.log。新整理的复核入口未在本轮内从空目录跑完全部层。

```sh
c++ -O3 -std=c++17 -shared -fPIC exactpolicy.cpp -o libexactpolicy.so
c++ -O3 -std=c++17 -shared -fPIC integerbell.cpp -o libintegerbell.so
c++ -O3 -std=c++17 -shared -fPIC guarded.cpp -o libguarded.so
c++ -O3 -std=c++17 -shared -fPIC dilute.cpp -o libdilute.so
python verify_full.py analytic5120
```

0.146666 的下界另经第二套实现复核，独立结果为 lower/independent_sealed666.json。局部补针的解析比较见 proofs/central_repair.md。
