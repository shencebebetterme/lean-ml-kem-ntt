/// Test-only access to the generated Montgomery constants.
pub fn probe_tables(z: &Zetas<i16, 128>) -> ([i16; 128], [i16; 128], i16, i16) {
    (z.zetas, z.zetas_qinv, z.inv_scale, z.inv_scale_qinv)
}
