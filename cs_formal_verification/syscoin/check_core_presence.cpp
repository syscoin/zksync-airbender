#include <native/proof.h>
#include <checkqueue.h>
#include <chrono>
#include <fstream>
#include <iostream>
#include <iterator>
#include <optional>
#include <stdexcept>
#include <string_view>

#include "receipt_source.inc"

// Supply the two observations made outside the extracted functions.
// There is no node, persisted index or chain-lock database in this test.
struct CBlockIndex {
    unsigned int nStatus;
    int64_t GetMedianTimePast() const { throw std::logic_error("unexpected legacy clock read"); }
};

struct ChainstateManager {
    bool done;
    bool HasCompletedInitialBlockDownload() const { return done; }
};

namespace llmq {
struct Prefix {
    bool authenticated;
    bool IsBTCCPrefixAuthenticated(const CBlockIndex&) const { return authenticated; }
    const CBlockIndex* GetBestChainLockIndex() const { throw std::logic_error("unexpected legacy path"); }
};
static const Prefix* chainLocksHandler{nullptr};
} // namespace llmq

enum class BlockValidationResult { BLOCK_AUX_DATA_INVALID };
struct BlockValidationState {
    bool fault{false};
    bool Invalid(BlockValidationResult, std::string_view reason)
    {
        if (reason != "poda-uncovered-data-unavailable") throw std::logic_error("unexpected refusal");
        fault = true;
        return false;
    }
};

using SteadyClock = std::chrono::steady_clock;
#define LogPrint(...) ((void)0)
#include "presence_source.inc"

using Bytes = std::vector<uint8_t>;

static void require(bool ok, const char* name)
{
    if (!ok) throw std::runtime_error(name);
}

static Bytes hex(std::string_view s)
{
    constexpr std::string_view digits = "0123456789abcdef";
    require(s.size() % 2 == 0, "odd width");
    Bytes out;
    for (size_t i = 0; i < s.size(); i += 2) {
        const auto high = digits.find(s[i]);
        const auto low = digits.find(s[i + 1]);
        require(high < 16 && low < 16, "invalid digit");
        out.push_back(static_cast<uint8_t>(16 * high + low));
    }
    return out;
}

int main(int argc, char** argv)
{
    require(argc == 2, "historical proof required");
    std::ifstream proof(argv[1], std::ios::binary);
    Bytes wire((std::istreambuf_iterator<char>(proof)), std::istreambuf_iterator<char>());
    require(wire.size() == 1272278, "historical proof length");
    for (const unsigned salt : {0u, 0x10005u}) {
        for (unsigned bits = 0; bits < 8; ++bits) {
            for (bool done : {false, true}) {
                for (int mode : {0, 1, 2}) {
                    const llmq::Prefix handler{mode == 2};
                    llmq::chainLocksHandler = mode == 0 ? nullptr : &handler;
                    const CBlockIndex index{salt | (bits << 13)};
                    for (bool initial : {false, true}) {
                        bool pending{initial};
                        BlockValidationState state;
                        const bool ok = CheckMissingPoDA({done}, index, state, pending);
                        require(state.fault == !ok, "missing failure marker");
                        std::cout << "missing " << index.nStatus << ' ' << done << ' ' << mode
                                  << ' ' << initial << ' ' << ok << ' ' << pending << '\n';
                    }
                }
            }
        }
    }
    llmq::chainLocksHandler = nullptr;
    const auto tag = hex("021d7011819ef85d5cba61763245aaa783ef0ccb91764619aa7f4ac4f8aabfc796");
    CNEVMData payload;
    require(DecodeNEVMVersionHash(tag, payload.nVersionHashType, payload.vchVersionHash), "decode");
    for (const int age : {7199, 7200, 7201, 28801}) {
        for (bool disk : {false, true}) {
            const std::optional<int64_t> reference = disk ? std::nullopt : std::optional<int64_t>{50000};
            for (int kind : {0, 1, 2, 3}) {
                auto row = payload;
                if (kind == 1) row.vchNEVMData = std::make_shared<const Bytes>();
                if (kind == 2) row.vchNEVMData = std::make_shared<const Bytes>(wire);
                if (kind == 3) row.vchNEVMData = std::make_shared<const Bytes>(1, 0);
                PoDAMAPMemory db;
                const auto result = ProcessNEVMDataHelper({row}, 50000-age, reference, db, false);
                const bool ok = result == ProcessNEVMDataResult::VALID;
                require(ok || result == ProcessNEVMDataResult::AUX_DATA_INVALID, "unexpected fault");
                require(db.size() == unsigned(ok), "failed row retained");
                if (ok) require(db.at(tag).nMedianTime == 50000-age, "wrong median time");
                std::cout << "presence " << age << ' ' << disk << ' ' << kind << ' ' << ok << '\n';
            }
        }
    }
}
