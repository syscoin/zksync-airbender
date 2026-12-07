// SPDX-License-Identifier: MIT
pragma solidity =0.8.38;

import {IVerificationRegistry} from "../src/GkrWhirVerifier.sol";
import {MergedBase} from "./MergedBase.sol";

/// Test-only receiver for one immutable, public upstream statement.
contract ExpectedMark is IVerificationRegistry {
    error WrongVerifier();
    error WrongStatement();
    error WrongRecursion();

    address private immutable verifier;
    bytes32 private immutable statement;
    bytes32 private immutable recursion;
    bool public marked;

    constructor(address verifier_, bytes32 statement_, bytes32 recursion_) {
        verifier = verifier_;
        statement = statement_;
        recursion = recursion_;
    }

    function markVerified(bytes32 publicInput, bytes32 auxInput) external {
        if (msg.sender != verifier) revert WrongVerifier();
        if (publicInput != statement) revert WrongStatement();
        if (auxInput != recursion) revert WrongRecursion();
        marked = true;
    }
}

contract StatementBoundControl is MergedBase {
    address private constant REGISTRY = 0x78D549f2A140923c517c23b008DFfE979B3c4E91;
    address private verifier;
    bytes private proof;
    bytes32 private statement;
    bytes32 private recursion;

    function setUp() external {
        verifier = _deploy("out/GkrWhirVerifier.sol/GkrWhirVerifier.json");
        proof = _hex(string.concat(DATA, "single_tx_calldata.hex"));
        (statement, recursion) = abi.decode(_hex(string.concat(DATA, "verified_mark.hex")), (bytes32, bytes32));
    }

    function installPolicy(bytes32 expectedStatement, bytes32 expectedRecursion) private {
        ExpectedMark policy = new ExpectedMark(verifier, expectedStatement, expectedRecursion);
        vm.etch(REGISTRY, address(policy).code);
    }

    function expectPolicyRejection(bytes4 expectedError) private {
        (bool ok, bytes memory reason) = verifier.call(proof);
        require(!ok && keccak256(reason) == keccak256(abi.encodeWithSelector(expectedError)), "wrong rejection");
        require(!ExpectedMark(REGISTRY).marked(), "failed proof marked");
    }

    function test_pinned_fixture_matches_both_words() external {
        installPolicy(statement, recursion);
        (bool ok, bytes memory result) = verifier.call(proof);
        require(ok && keccak256(result) == keccak256(abi.encode(statement, recursion)), "wrong statement");
        require(ExpectedMark(REGISTRY).marked(), "verification not reported");
    }

    function test_genuine_proof_for_a_different_statement_is_rejected() external {
        installPolicy(statement ^ bytes32(uint256(1)), recursion);
        expectPolicyRejection(ExpectedMark.WrongStatement.selector);
    }

    function test_genuine_proof_for_a_different_recursion_chain_is_rejected() external {
        installPolicy(statement, recursion ^ bytes32(uint256(1)));
        expectPolicyRejection(ExpectedMark.WrongRecursion.selector);
    }

    function test_caller_cannot_report_mark_directly() external {
        installPolicy(statement, recursion);
        (bool ok, bytes memory reason) = REGISTRY.call(abi.encodeCall(IVerificationRegistry.markVerified, (statement, recursion)));
        require(!ok && keccak256(reason) == keccak256(abi.encodeWithSelector(ExpectedMark.WrongVerifier.selector)), "caller accepted");
        require(!ExpectedMark(REGISTRY).marked(), "unverified mark recorded");
    }

    function test_modified_proof_does_not_mark_the_statement() external {
        installPolicy(statement, recursion);
        bytes memory wrongProof = proof;
        wrongProof[wrongProof.length - 1] ^= 0x01;
        (bool ok,) = verifier.call(wrongProof);
        require(!ok && !ExpectedMark(REGISTRY).marked(), "modified proof accepted");
    }
}
