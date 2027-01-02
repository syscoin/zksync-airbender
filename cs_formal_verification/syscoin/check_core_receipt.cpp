#include <native/proof.h>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string_view>

#include "receipt_source.inc"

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

static bool check_blob(const Bytes& proof, const Bytes& carrier)
{
    CNEVMData blob;
    require(DecodeNEVMVersionHash(carrier, blob.nVersionHashType, blob.vchVersionHash), "decode");
    require(blob.nVersionHashType == 2 && blob.vchVersionHash == carrier, "native tag");
    require(EncodeNEVMVersionHash(blob.vchVersionHash, blob.nVersionHashType) == carrier, "encode");
    require(!CBlobCheck(&blob)(), "absent data");
    blob.vchNEVMData = std::make_shared<const Bytes>(proof);
    return CBlobCheck(&blob)();
}

static void refused(const Bytes& proof, const Bytes& carrier)
{
    std::array<uint8_t, 64> out;
    out.fill(0x5a);
    require(!sysnat_verify(proof.data(), proof.size(), out.data()), "unexpected verifier success");
    require(std::all_of(out.begin(), out.end(), [](uint8_t b) { return b == 0x5a; }), "output changed");
    require(!check_blob(proof, carrier), "unexpected blob success");
}

int main(int argc, char** argv)
{
    require(argc == 2, "expected historical NC4 file");
    std::ifstream in(argv[1], std::ios::binary);
    require(in.good(), "cannot open NC4");
    Bytes wire(std::istreambuf_iterator<char>{in}, {});
    require(!in.bad() && wire.size() == 1272278, "historical wire size");
    const auto payload = hex("ff09ebc1e29e9640af5e393a7cb85d8747eaf8426188ff36fe96e3f1b57a9ee35bdb824660893b91f768ffaf9f21141525350b1ac5d05b5721d233d35c0f3612");
    const auto historical = hex("021d7011819ef85d5cba61763245aaa783ef0ccb91764619aa7f4ac4f8aabfc796");
    const auto other = hex("0255123793e2c36c22da132f8c754376b7c7abf0cd08fc0cd2fa96712ab99e722c");
    Bytes out(64);
    require(sysnat_verify(wire.data(), wire.size(), out.data()) && out == payload, "verified payload");
    require(check_blob(wire, historical), "historical tagged receipt");
    require(!check_blob(wire, other), "different recursion identity");
    auto changed = historical;
    changed.back() ^= 1;
    require(!check_blob(wire, changed), "changed digest");
    changed = historical;
    changed.front() = 1;
    require(!CheckNativeReceipt(wire, changed), "different tag");
    require(!CheckNativeReceipt(wire, Bytes(historical.begin() + 1, historical.end())), "untagged digest");
    changed = historical;
    changed.push_back(0);
    require(!CheckNativeReceipt(wire, changed), "appended byte");
    refused({}, historical);
    refused({0x4e, 0x43, 0x0c, 0x04, 0x80, 0, 0, 0, 3}, historical);
    wire.pop_back();
    refused(wire, historical);
    std::cout << "PASS historical receipt, native tag, digest, identity, absent and invalid data controls\n";
}
