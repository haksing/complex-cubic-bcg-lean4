/* Native PARI/GP 2.19.1 Certification for P8-D §D3.3 Outstanding Field Models:
 *   1. Discriminant -108 degree-18 comparator field k(zeta_9), k = Q(2^{1/3})
 *   2. Discriminant -588 degree-18 field H = k(theta, sqrt(-3)), f_pub and g_pub
 *   3. Discriminants -283, -1371, -3267 narrow ray class groups at conductor 4O
 */

check_model108() =
{
  my(B108, N108, T108, C108, D108, A108, R108, Dmax108);
  my(Tdisc108_cyc, Idx108_cyc, Tdisc108_tri, Idx108_tri);

  print("=== MODEL 1: Delta = -108 degree-18 field k(zeta_9) ===");

  B108 = bnfinit(y^3 - 2, 1);
  if(bnfcertify(B108) != 1, error("-108 bnfcertify failed"));
  N108 = B108.nf;
  print("  bnfcertify = 1, disc(k) = ", N108.disc, ", h_k = ", B108.no);

  T108 = polcyclo(9, x);
  if(rnfisabelian(N108, T108) != 1, error("-108 rnfisabelian failed"));
  print("  rnfisabelian = 1");

  C108 = rnfconductor(B108, T108);
  D108 = rnfdisc(N108, T108)[1];
  A108 = abs(N108.disc)^6 * idealnorm(N108, D108);
  R108 = rnfequation(N108, T108);
  Dmax108 = abs(nfdisc(R108));

  if(A108 != 2529990231179046912 || Dmax108 != 2529990231179046912,
    error("-108 deg-18 disc mismatch")
  );

  /* Check both tensor orders. */
  Tdisc108_cyc = abs(poldisc(y^3 - 2))^6 * abs(poldisc(polcyclo(9, x)))^3;
  Idx108_cyc = sqrtint(Tdisc108_cyc / Dmax108);
  if(Idx108_cyc^2 * Dmax108 != Tdisc108_cyc || Idx108_cyc != 2187,
    error("-108 cyclotomic tensor index mismatch")
  );

  Tdisc108_tri = abs(poldisc(y^3 - 2))^6 * (abs(poldisc(x^3 - 3*x + 1))^2 * abs(poldisc(x^2 + 3))^3)^3;
  Idx108_tri = sqrtint(Tdisc108_tri / Dmax108);
  if(Idx108_tri^2 * Dmax108 != Tdisc108_tri || Idx108_tri != 30233088,
    error("-108 3-factor tensor index mismatch")
  );

  print("  rnfconductor = ", C108[1], ", |Delta_H| = ", Dmax108, ", idx(Z[c](x)Z[zeta_9]) = ", Idx108_cyc, ", idx(Z[c](x)Z[theta_9](x)Z[sqrt(-3)]) = ", Idx108_tri, " [EXACT MATCH]");
  print("  STATUS: PASS_NATIVE_PARI_CERT");
}

/* Certify a published relative sextic and return its absolute equation. */
check_pub588(tag, B588, P, expected_idx) =
{
  my(N588 = B588.nf, R, C, D, Ncond, ND, A, Dmax);
  my(Ndisc, Idx, irreducible, abelian);

  print("  --- ", tag, " ---");
  print("  ", tag, "(x,y) = ", P);

  R = rnfequation(N588, P);
  if(poldegree(R, x) != 18,
    error(Str("-588 ", tag, ": absolute degree mismatch"))
  );

  irreducible = polisirreducible(R);
  if(irreducible != 1,
    error(Str("-588 ", tag, ": relative irreducibility failed"))
  );
  print("  polisirreducible(rnfequation(N588, ", tag, ")) = ", irreducible);

  abelian = rnfisabelian(N588, P);
  if(abelian != 1,
    error(Str("-588 ", tag, ": rnfisabelian failed"))
  );
  print("  rnfisabelian(", tag, ") = ", abelian);

  C = rnfconductor(B588, P);
  if(type(C) != "t_VEC",
    error(Str("-588 ", tag, ": rnfconductor failed"))
  );

  Ncond = idealnorm(N588, C[1][1]);
  if(Ncond != 3 || C[1][2] != [1],
    error(Str("-588 ", tag, ": conductor mismatch, norm = ", Ncond, ", arch = ", C[1][2]))
  );
  print("  rnfconductor(", tag, ") = ", C[1], ", finite norm = ", Ncond, ", arch = ", C[1][2]);

  D = rnfdisc(N588, P)[1];
  ND = idealnorm(N588, D);
  if(ND != 27,
    error(Str("-588 ", tag, ": relative discriminant norm mismatch, got ", ND))
  );

  A = abs(N588.disc)^6 * ND;
  if(A != 1115906277282951168,
    error(Str("-588 ", tag, ": discriminant tower formula mismatch, got ", A))
  );

  Dmax = abs(nfdisc(R));
  if(Dmax != 1115906277282951168,
    error(Str("-588 ", tag, ": absolute maximal-order discriminant mismatch, got ", Dmax))
  );

  print("  Norm(relative discriminant) = ", ND);
  print("  |disc(k)|^6 * Norm(relative discriminant) = ", A);
  print("  |nfdisc(rnfequation(N588, ", tag, "))| = ", Dmax);

  /* Compute disc_x(P) in Z[y], then reduce modulo the defining cubic.
   * The algebraic norm of this t_POLMOD is the exact norm from k to Q.
   */
  Ndisc = abs(norm(Mod(poldisc(P, x), y^3 - y^2 + 5*y + 1)));

  if(type(Ndisc) != "t_INT" || Ndisc <= 0,
    error(Str("-588 ", tag, ": invalid polynomial discriminant norm, got ", Ndisc))
  );

  if(Ndisc % 27 != 0,
    error(Str("-588 ", tag, ": polynomial discriminant norm is not divisible by 27"))
  );

  Idx = sqrtint(Ndisc / 27);

  if(Idx^2 * 27 != Ndisc,
    error(Str("-588 ", tag, ": relative power-order index square identity failed"))
  );

  if(Idx != expected_idx,
    error(Str("-588 ", tag, ": relative power-order index mismatch, expected ", expected_idx, ", got ", Idx))
  );

  print("  |Norm_k/Q(disc_x(", tag, "))| = ", Ndisc);
  print("  Relative power-order additive index [O_H : O_k[alpha_", tag, "]] = ", Idx, " [EXACT MATCH]");

  return(R);
}

/* Require the full vector of 18 absolute field isomorphisms. */
check_iso18(tag, iso) =
{
  if(type(iso) == "t_VEC" && #iso == 18,
    print("  #nfisisom(", tag, ") = ", #iso, " [EXACT MATCH]"),
    error(Str("-588 nfisisom(", tag, "): expected 18 isomorphisms, got ", if(type(iso) == "t_VEC", #iso, 0)))
  );
}

check_model588() =
{
  my(B588, N588, fpub, gpub, R_fpub, R_gpub);
  my(Pth, Rcomp, Dcomp, Tdisc588, Idx588);

  print("=== MODEL 2: Delta = -588 degree-18 field H = k(theta, sqrt(-3)), f_pub and g_pub ===");

  B588 = bnfinit(y^3 - y^2 + 5*y + 1, 1);
  if(bnfcertify(B588) != 1, error("-588 bnfcertify failed"));
  N588 = B588.nf;

  if(N588.disc != -588, error("-588 base disc mismatch"));
  print("  bnfcertify = 1, disc(k) = ", N588.disc, ", h_k = ", B588.no);

  fpub = x^6 + (3*y + 3)*(x^5 + x) + (-y^2 + y + 2)*(x^4 + x^2) + (7*y^2 + 3*y + 1)*x^3 + 1;
  gpub = x^6 + (-y^2 + 4*y - 1)*(x^5 + x) + (-7*y^2 + 10*y + 5)*(x^4 + x^2) + (-22*y^2 - 17*y - 6)*x^3 + 1;

  R_fpub = check_pub588("f_pub", B588, fpub, 22247314453125);
  R_gpub = check_pub588("g_pub", B588, gpub, 6136764953250807);

  /* Independently construct the compositum k(theta, sqrt(-3)). */
  Pth = polcompositum(x^3 + x^2 - 2*x - 1, x^2 + 3)[1];
  Rcomp = rnfequation(N588, Pth);

  if(poldegree(Rcomp, x) != 18 || polisirreducible(Rcomp) != 1,
    error("-588 compositum degree or irreducibility mismatch")
  );

  Dcomp = abs(nfdisc(Rcomp));
  if(Dcomp != 1115906277282951168,
    error(Str("-588 compositum disc mismatch, got ", Dcomp))
  );
  print("  |Delta_H| for k(theta, sqrt(-3)) = ", Dcomp);

  /* Verify all three pairwise absolute field isomorphism counts. */
  check_iso18("R_fpub, Rcomp", nfisisom(R_fpub, Rcomp));
  check_iso18("R_gpub, Rcomp", nfisisom(R_gpub, Rcomp));
  check_iso18("R_fpub, R_gpub", nfisisom(R_fpub, R_gpub));

  /* Verify the three-factor tensor-order additive index. */
  Tdisc588 = abs(poldisc(y^3 - y^2 + 5*y + 1))^6 * (abs(poldisc(x^3 + x^2 - 2*x - 1))^2 * abs(poldisc(x^2 + 3))^3)^3;
  Idx588 = sqrtint(Tdisc588 / Dcomp);

  if(Idx588^2 * Dcomp != Tdisc588 || Idx588 != 1626379776,
    error(Str("-588 tensor index mismatch, got ", Idx588))
  );

  print("  |Delta_H| = ", Dcomp, ", tensor_index = ", Idx588, " [EXACT MATCH]");
  print("  STATUS: PASS_NATIVE_PARI_CERT");
}

check_ray4(tag, f, expected_disc, expected_h, expected_no2, expected_cyc2, expected_no4, expected_cyc4) =
{
  my(B = bnfinit(f, 1), N, R2, R4);

  if(bnfcertify(B) != 1,
    error(Str(tag, ": bnfcertify failed"))
  );

  N = B.nf;
  if(N.disc != expected_disc || B.no != expected_h,
    error(Str(tag, ": base invariant mismatch, disc = ", N.disc, ", h_k = ", B.no))
  );

  R2 = bnrinit(B, [2, [1]]);
  R4 = bnrinit(B, [4, [1]]);

  if(R2.no != expected_no2 || R2.cyc != expected_cyc2,
    error(Str(tag, ": Cl+(2O) mismatch, expected order ", expected_no2, " cyc ", expected_cyc2, ", got order ", R2.no, " cyc ", R2.cyc))
  );

  if(R4.no != expected_no4 || R4.cyc != expected_cyc4,
    error(Str(tag, ": Cl+(4O) mismatch, expected order ", expected_no4, " cyc ", expected_cyc4, ", got order ", R4.no, " cyc ", R4.cyc))
  );

  print("  ", tag, ": disc=", N.disc, ", h_k=", B.no, ", |Cl+(2O)|=", R2.no, " cyc=", R2.cyc, ", |Cl+(4O)|=", R4.no, " cyc=", R4.cyc, " [EXACT MATCH]");
  print("  STATUS: PASS_NATIVE_PARI_CERT");
}

certify_p8d() =
{
  check_model108();
  check_model588();

  print("=== MODEL 3: Narrow ray class groups at conductor 4O for -283, -1371, -3267 ===");

  check_ray4("Delta-283_4O",  y^3 + 4*y - 1,         -283,  2, 2, [2], 16, [4, 2, 2]);
  check_ray4("Delta-1371_4O", y^3 + 4*y^2 + 8*y - 1, -1371, 4, 4, [4], 32, [8, 2, 2]);
  check_ray4("Delta-3267_4O", y^3 - 11,              -3267, 2, 6, [6], 24, [6, 2, 2]);

  print("=== ALL P8-D NATIVE PARI/GP DEGREE-18 & 4O CERTIFICATIONS PASSED ===");
}

/* Abort with nonzero exit status on any failed assertion or GP error. */
iferr(certify_p8d(), E, print("=== P8-D CERTIFICATION FAILED === ", E); quit(1));
quit(0);
