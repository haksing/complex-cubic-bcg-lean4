/* Native PARI/GP Certification Driver for Phase 8 Field Models:
 *   1. P8-B quartic benchmark at Delta = -283 (f = P_2^2)
 *   2. P8-C F_0: Delta = -283 (h_k = 2, f = P_2^2, deg 4)
 *   3. P8-C F_4: Delta = -1371 (h_k = 4, f = P_2^2, deg 8)
 *   4. P8-C F_R: Delta = -1371 (h_k = 4, f = Q_3, deg 8)
 *   5. P8-C F_11: Delta = -3267, Q(11^{1/3}) (h_k = 2, f = P_2^3, deg 4)
 *
 * Strict certification order per PARI/GP manual:
 *   polynomial validation (degree, constant coeff, reciprocity)
 *   -> bnfinit(f, 1) -> bnfcertify(B) == 1
 *   -> rnfisabelian(N, T) == 1
 *   -> rnfconductor(B, T)
 *   -> rnfdisc(N, T)
 *   -> absolute maximal-order discriminant cross-check via rnfequation + nfdisc
 */

check_reciprocal(T, expected_deg) =
{
  my(d = poldegree(T), c0, cd);
  if(d != expected_deg, error("degree mismatch"));
  c0 = polcoef(T, 0);
  cd = polcoef(T, d);
  if(c0 != 1 || cd != 1, error("monic/constant-1 mismatch"));
  for(k = 0, d,
    if(polcoef(T, k) != polcoef(T, d - k), error("reciprocity mismatch"))
  );
  print("  poly_check: deg=", d, " monic=1 c0=1 reciprocal=1");
}

certify_model(label, f, T, expected_deg, p, r, e, b, h, expected_abs_disc) =
{
  my(B, N, C, D, P, A, Rabs, Dmax, fnorm, dnorm, rnfc, gstruct);
  print("=== MODEL: ", label, " ===");
  print("  base f(y) = ", f);
  print("  rel  T(x) = ", T);
  check_reciprocal(T, expected_deg);

  B = bnfinit(f, 1);
  if(bnfcertify(B) != 1, error(Str(label, ": bnfcertify failed")));
  N = B.nf;
  print("  bnfcertify = 1, disc(k) = ", N.disc, ", h_k = ", B.no, ", cyc = ", B.cyc);
  if(B.no != h, error(Str(label, ": class number mismatch")));

  if(rnfisabelian(N, T) != 1, error(Str(label, ": rnfisabelian failed")));
  print("  rnfisabelian = 1");

  C = rnfconductor(B, T);
  P = idealhnf(N, p, y - r);
  if(idealnorm(N, P) != p, error(Str(label, ": prime ideal norm mismatch")));
  if(idealhnf(N, C[1][1]) != idealhnf(N, idealpow(N, P, e)), error(Str(label, ": finite conductor mismatch")));
  if(C[1][2][1] != 1, error(Str(label, ": infinite conductor mismatch")));
  fnorm = idealnorm(N, C[1][1]);
  print("  rnfconductor = ", C[1], ", N(f_fin) = ", fnorm, ", ray_group_struct = ", C[2]);

  D = rnfdisc(N, T)[1];
  if(idealhnf(N, D) != idealhnf(N, idealpow(N, P, b)), error(Str(label, ": relative discriminant mismatch")));
  dnorm = idealnorm(N, D);
  A = abs(N.disc)^expected_deg * dnorm;
  print("  rnfdisc = ", D, ", N(d_rel) = ", dnorm, ", |Delta_L| = ", A);
  if(expected_abs_disc > 0 && A != expected_abs_disc, error(Str(label, ": abs disc mismatch")));

  /* Absolute maximal-order discriminant cross-check */
  Rabs = rnfequation(N, T);
  Dmax = abs(nfdisc(Rabs));
  if(Dmax != A, error(Str(label, ": maximal-order nfdisc mismatch")));
  print("  maximal_order_abs_disc (nfdisc(rnfequation)) = ", Dmax, " [EXACT MATCH]");
  print("  STATUS: PASS_NATIVE_PARI_CERT");
}

f0  = y^3 + 4*y - 1;
f4  = y^3 + 4*y^2 + 8*y - 1;
f11 = y^3 - 11;

/* 1. P8-B -283 quartic benchmark */
TB = x^4 - (3 + y^2)*x^3 + (4 + y + y^2)*x^2 - (3 + y^2)*x + 1;
certify_model("P8B_Delta-283_quartic", f0, TB, 4, 2, 1, 2, 4, 2, 102627966736);

/* 2. P8-C F_0 (-283, deg 4, P_2^2) */
T0 = x^4 - (2 + y + y^2)*x^3 + (3 - y)*x^2 - (2 + y + y^2)*x + 1;
certify_model("P8C_F0_Delta-283_deg4", f0, T0, 4, 2, 1, 2, 4, 2, 102627966736);

/* 3. P8-C F_4 (-1371, deg 8, P_2^2) - single-line grouped expression */
T4 = x^8 - (3 + y)*(x^7 + x) + (2 + 8*y + 2*y^2)*(x^6 + x^2) + (-1 + 14*y + 3*y^2)*(x^5 + x^3) + (-5 + 16*y + 3*y^2)*x^4 + 1;
certify_model("P8C_F4_Delta-1371_deg8_P2sq", f4, T4, 8, 2, 1, 2, 8, 4, 0);

/* 4. P8-C F_R (-1371, deg 8, Q_3) - single-line grouped expression */
TR = x^8 + (2 - 17*y + y^2)*(x^7 + x) + (-20 + 157*y + 122*y^2)*(x^6 + x^2) + (-228 + 1881*y + 403*y^2)*(x^5 + x^3) + (-114 + 1026*y - 563*y^2)*x^4 + 1;
certify_model("P8C_FR_Delta-1371_deg8_Q3", f4, TR, 8, 3, 1, 1, 4, 4, 0);

/* 5. P8-C F_11 (-3267, Q(11^{1/3}), deg 4, P_2^3) */
T11 = x^4 - (89 + 27*y - 30*y^2)*(x^3 + x) + (1926 - 459*y - 183*y^2)*x^2 + 1;
certify_model("P8C_F11_Delta-3267_deg4_P2cube", f11, T11, 4, 2, 1, 3, 6, 2, 0);

print("=== ALL 5 PHASE-8 NATIVE PARI/GP CERTIFICATIONS PASSED ===");
quit;
