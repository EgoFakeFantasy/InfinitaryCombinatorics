import LimitBasis

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω κ α B R b A T W C S D V w f E : M.Domain}

variable (M : Structure.{u}) in
set_predicate Indexed_d / indexed_m (B R b f a x) in M :=
  ⟪∃ d i t, kpair_sat_l(a, d, i) ∧ kpair_sat_l(x, d, t) ∧
    nvalue_sat_l(B, R, B, b, f, d, t, i)⟫

/-- Decide the injection value, then strengthen the first coordinate
into E. The name pool need not be small. -/
theorem index_condition (O : Cond_order_d M B R B) (h : Two_step_d M B R B b A T W C S)
    (L : Cond_order_d M C S C) (nt : Name_d M B T)
    (inj : Inj_name_d M B R B b A w f) (chk : Check_d M b κ w)
    (basis : Basis_d pairs B R κ E) {x} (hx : M.mem x C) :
    ∃ d i s y, M.mem d E ∧ M.mem i κ ∧ KPair_d M y d s ∧ Below_d M C S C y x ∧
      Nvalue_d M B R B b f d s i := by
  obtain_dep ⟨p, s, xp, sw, pb, sm⟩ := (h.conditions x).mp hx
  have ns : Name_d M B s := ⟨W, sw, h.closed⟩
  obtain_dep ⟨q, i, qp, ik, v, cv, sv⟩ := fn_name_index_l O zf (inj_name_function_l inj)
    h.base h.base chk pb ns sm
  obtain_dep ⟨d, dq, de⟩ := basis.2.2 q qp.1
  obtain_dep ⟨y, yd, yx⟩ := two_step_lift_l O zf h L nt hx xp (below_trans_l O pb.1 dq qp)
  have nv := check_name_l M (check_range_l M zf) h.base cv
  exact ⟨d, i, s, y, de, ik, yd, yx, v, cv,
    (rel_force_regular_l O zf inj.2.2.1 ns nv).1 q d qp.1 dq sv⟩

include Z in
/-- Conditions with a common first coordinate and a common forced index
are equivalent in the original two-step preorder. -/
theorem same_index (O : Cond_order_d M B R B) (h : Two_step_d M B R B b A T W C S)
    (L : Cond_order_d M C S C) (nt : Name_d M B T)
    (inj : Inj_name_d M B R B b A w f) {d i x y s t}
    (hx : M.mem x C) (hy : M.mem y C) (xd : KPair_d M x d s) (yd : KPair_d M y d t)
    (si : Nvalue_d M B R B b f d s i) (ti : Nvalue_d M B R B b f d t i) :
    Entry_d M x y S := by
  obtain_dep ⟨v, cv, sv⟩ := si
  obtain_dep ⟨u, cu, tu⟩ := ti
  have eq := check_unique_l M Z.1 (check_ind_l M zf) b i u v cu cv
  subst u
  obtain ⟨sw, db, _⟩ := (two_step_mem_l h xd).mp hx
  have ns : Name_d M B s := ⟨W, sw, h.closed⟩
  have ny : Name_d M B t := ⟨W, ((two_step_mem_l h yd).mp hy).1, h.closed⟩
  have nv := check_name_l M (check_range_l M zf) h.base cv
  have st := inj_name_eq_l O zf inj h.base db ns ny nv sv tu
  have tt := ((two_step_le_l h hy hy yd yd).mp (L.refl y hy)).2
  exact (two_step_le_l h hx hy xd yd).mpr ⟨below_refl_l O db.1 db.2.1,
    (rel_force_congr_l O zf nt ns ny ny ny db.1 db.2.1 st (eq_force_refl_l O zf db.1 ny)).mpr tt⟩

theorem two_basis (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal pairs ω κ)
    (O : Cond_order_d M B R B) (h : Two_step_d M B R B b A T W C S)
    (L : Cond_order_d M C S C) (nt : Name_d M B T)
    (inj : Inj_name_d M B R B b A w f) (chk : Check_d M b κ w)
    (basis : Basis_d pairs B R κ E) : HasBasis_d pairs C S κ := by
  obtain_dep ⟨P, prod⟩ := ZF.exists_cartesianProduct zf pairs E κ
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs κ
  have size := ZF.infinite_product_l pairs zf hw inf basis.2.1 ⟨id, bij.1⟩ prod
  let η := ((((Definable.nilEnv B).push B).push R).push b).push f
  let φ : BinarySchema 4 := {
    code := closedₛ indexed_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read a x : φ.denote η a x ↔ Indexed_d M B R b f a x :=
    readₛ indexed_sat_l M Z.1 ((η.push a).push x) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  apply small_refiners Z inf.1.1 size φ η
  intro x hx
  obtain_dep ⟨d, i, s, y, de, ik, yd, yx, si⟩ := index_condition Z O h L nt inj chk basis hx
  obtain_dep ⟨a, di⟩ := (pairs).total d i
  refine ⟨a, (prod a).mpr ⟨d, de, i, ik, di⟩, ⟨y, yx.1, (read a y).mpr ⟨d, i, s, di, yd, si⟩⟩, ?_⟩
  intro z hz hφ
  obtain_dep ⟨d', i', t, di', zd, ti⟩ := (read a z).mp hφ
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M di di'
  exact ⟨hz, fun eq => KP.mem_irrefl_d kp C (eq ▸ hz),
    L.trans z y x hz yx.1 hx (same_index Z O h L nt inj hz yx.1 zd yd ti si) yx.2.2⟩

theorem repr_basis {J} (ord : M.IsOrdinal κ)
    (bij : M.IsSetBijectionFromTo pairs J C D)
    (edge : ∀ c d p q, Entry_d M c p J → Entry_d M d q J →
      (Entry_d M p q V ↔ Entry_d M c d S)) (basis : HasBasis_d pairs C S κ) :
    HasBasis_d pairs D V κ := by
  obtain_dep ⟨H, _, size, dense⟩ := basis
  let η := (Definable.nilEnv J).push J
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have read x p : φ.denote η x p ↔ Entry_d M x p J :=
    readₛ entry_sat_l M Z.1 ((η.push x).push p) (.bound 1) .newest (.bound 2)
  apply small_refiners Z ord size φ η
  intro p hp
  obtain_dep ⟨x, hx, xp⟩ := bij.2 p hp
  obtain_dep ⟨y, yx, hy⟩ := dense x hx
  obtain_dep ⟨q, hq, yq⟩ := bij.1.1.2.2 y yx.1
  exact ⟨y, hy, ⟨q, hq, (read y q).mpr yq⟩, fun r hr h =>
    ⟨hr, fun eq => KP.mem_irrefl_d kp D (eq ▸ hr), (edge y x r p ((read y r).mp h) xp).mpr yx.2.2⟩⟩

/-- One name works in every generic. This is the only use of the
maximum principle for numbering the second coordinate. -/
theorem injection_name (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : Cond_order_d M B R B) (hb : M.mem b B) (na : Name_d M B A) (nw : Name_d M B w)
    (valid : ∀ U, (gen : Generic_d M B R B U) → U b → ∀ Q H,
      Qval_d M B R B U A Q → Qval_d M B R B U w H →
      (extension_l M zf B R B U).CardinalLessOrEqual (pairing (preserves_zfc_l O Z gen)) Q H) :
    ∃ f, Inj_name_d M B R B b A w f := by
  let η := ord_env_l M A w
  let φ : UnarySchema 2 := { code := closedₛ inj_body_m }
  have names : ∀ i, Name_d M B (η.bound i) := Fin.cases na (fun _ => nw)
  obtain_dep ⟨f, nf, _, mx⟩ := maximum_l O Z φ η names
  have bn : b ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ hb)
  refine ⟨f, na, nw, nf, (mx b hb bn).mp ?_⟩
  apply forces_countable_l O zf enum onto (.existsE inj_body_m) inj_body_closed_l η names hb bn
  intro U gen gb σ vals
  obtain_dep ⟨j, hj⟩ := valid U gen gb _ _ (vals 0) (vals 1)
  rw [Formula.satisfies_exists_iff]
  exact ⟨j, (Formula.satisfies_isInjectionFromTo_iff (pairing (preserves_zfc_l O Z gen))
    (extension_ext_l O zf gen) (σ.push j) .newest (.bound 1) (.bound 2)).mpr hj⟩

end InfinitaryCombinatorics.CountableSupport
