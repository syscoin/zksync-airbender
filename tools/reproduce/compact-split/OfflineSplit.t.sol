// SPDX-License-Identifier: MIT
pragma solidity =0.8.28;

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function envBytes32(string calldata key) external view returns (bytes32);
}

contract OfflineSplit {
    Vm private constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    address private wrap;
    bytes32 private reportedStatement;
    bytes32 private reportedRecursion;
    bool private marked;

    function markVerified(bytes32 publicInput, bytes32 auxInput) external {
        require(msg.sender == wrap && !marked, "unexpected verifier callback");
        reportedStatement = publicInput;
        reportedRecursion = auxInput;
        marked = true;
    }

    function deploy(bytes memory init) private returns (address deployed) {
        require(init.length > 0 && init.length <= 49152, "invalid Osaka initcode size");
        assembly ("memory-safe") {
            deployed := create(0, add(init, 32), mload(init))
        }
        require(deployed.code.length > 0 && deployed.code.length <= 24576, "invalid Osaka runtime size");
    }

    function test_offline_split_proof() external {
        string memory json = vm.readFile("./inputs/verifier.json");
        address setup = deploy(vm.parseJsonBytes(json, ".setup.initcode"));
        bytes32 setupHash = vm.parseJsonBytes32(json, ".setup.runtime_hash");
        require(setup.codehash == setupHash, "setup runtime hash mismatch");
        uint256 pc = vm.parseJsonUint(json, ".final_pc");
        require(pc <= type(uint32).max, "invalid final PC");
        bytes memory creation = vm.parseJsonBytes(json, ".wrap_creation");
        wrap = deploy(bytes.concat(creation, abi.encode(address(this), setup, setupHash, uint32(pc))));
        bytes32 statement = vm.envBytes32("V33_EXPECTED_STATEMENT");
        bytes32 recursion = vm.envBytes32("V33_EXPECTED_RECURSION");
        bytes memory proof = vm.readFileBinary("./inputs/proof.bin");
        uint256 beforeCall = gasleft();
        (bool ok, bytes memory result) = wrap.call(proof);
        if (!ok) {
            // Proof checks in the pinned verifier use revert(0, 0). A callback
            // error or a callee exhausting its EIP-150 gas is an execution fault.
            require(result.length == 0 && gasleft() > beforeCall / 32, "verifier execution fault");
            revert("V33 proof rejected");
        }
        require(marked, "registry callback missing");
        require(keccak256(result) == keccak256(abi.encode(reportedStatement, reportedRecursion)), "verifier return and callback disagree");
        require(reportedStatement == statement && reportedRecursion == recursion, "V33 public words rejected");
    }
}
