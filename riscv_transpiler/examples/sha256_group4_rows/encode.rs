use riscv_transpiler::witness::delegation::sha256_group4::Sha256Group4DelegationWitness as Row;
use std::io::{self, Write};

pub fn write_rows(mut out: impl Write, rows: &[Row]) -> io::Result<()> {
    for row in rows {
        out.write_all(&row.write_timestamp.to_le_bytes())?;
        for access in row.reg_accesses.iter().chain(&row.indirect_writes) {
            out.write_all(&access.read_value.to_le_bytes())?;
            out.write_all(&access.write_value.to_le_bytes())?;
            out.write_all(&access.timestamp.as_scalar().to_le_bytes())?;
        }
    }
    out.flush()
}
