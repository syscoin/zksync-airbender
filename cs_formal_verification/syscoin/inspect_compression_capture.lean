import NativeWorkCompressionCapture
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum

def main (args : List String) : IO UInt32 := CompressionCapture.run args
