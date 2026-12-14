import Separative

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {B R b A T W C S D V F : M.Domain}

theorem repr_separative (bij : M.IsSetBijectionFromTo pairs F C D)
    (ord : ∀ c d p q, Entry_d M c p F → Entry_d M d q F →
      (Entry_d M p q V ↔ Entry_d M c d S)) (sep : Separative_d M C S) :
    Separative_d M D V := by
  intro x hx y hy cmp
  obtain_dep ⟨p, hp, px⟩ := bij.2 x hx
  obtain_dep ⟨q, hq, qy⟩ := bij.2 y hy
  apply (ord p q x y px qy).mpr
  apply sep p hp q hq
  intro r hr rp
  obtain_dep ⟨z, hz, rz⟩ := bij.1.1.2.2 r hr
  obtain_dep ⟨u, hu, uz, uy⟩ := cmp z hz ((ord r p z x rz px).mpr rp)
  obtain_dep ⟨w, hw, wu⟩ := bij.2 u hu
  exact ⟨w, hw, (ord w r u z wu rz).mp uz, (ord w q u y wu qy).mp uy⟩

variable (M : Structure.{u}) in
set_predicate CommonFirst_d / commonFirst_m (C S x y p) in M :=
  ⟪∃ z ∈ C, (∃ s, kpair_sat_l(z, p, s)) ∧ entry_sat_l(z, x, S) ∧ entry_sat_l(z, y, S)⟫

include Z in
/-- Predensity of common refinements survives taking the fiber over G.
Meet the projection of the common refinements in G, below a lift of the
specified second condition. -/
theorem fiber_common (O : Cond_order_d M B R B) (h : Two_step_d M B R B b A T W C S)
    (L : Cond_order_d M C S C) (nt : Name_d M B T)
    {x y} (hx : M.mem x C)
    (cmp : ∀ r, M.mem r C → Entry_d M r x S →
      ∃ z, M.mem z C ∧ Entry_d M z r S ∧ Entry_d M z y S)
    {j p s} (hj : M.mem j C) (jx : Entry_d M j x S) (jp : KPair_d M j p s)
    {U} (gen : Generic_d M B R B U) (gp : U p) :
    ∃ a, U a ∧ CommonFirst_d M C S j y a := by
  let ρ := ((((Definable.nilEnv C).push C).push S).push j).push y
  let φ : UnarySchema 4 := {
    code := closedₛ commonFirst_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read a : φ.denote ρ a ↔ CommonFirst_d M C S j y a :=
    readₛ commonFirst_sat_l M Z.1 (ρ.push a) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E, spec⟩ := ZF.separation_exists_d zf φ ρ B
  have dense : Dense_d M B R B (fun a => M.mem a E) p := by
    intro d dp
    obtain_dep ⟨r, rd, rj⟩ := two_step_lift_l O zf h L nt hj jp dp
    obtain_dep ⟨z, hz, zr, zy⟩ := cmp r rj.1 (L.trans r j x rj.1 hj hx rj.2.2 jx)
    obtain_dep ⟨a, t, za, _⟩ := (h.conditions z).mp hz
    have ad := ((two_step_le_l h hz rj.1 za rd).mp zr).1
    exact ⟨a, ad, (spec a).mpr ⟨ad.1, (read a).mpr ⟨z, hz, ⟨t, za⟩,
      L.trans z r j hz rj.1 hj zr rj.2.2, zy⟩⟩⟩
  obtain_dep ⟨a, ga, ha⟩ := gen.meets p gp E dense
  exact ⟨a, ga, (read a).mp ((spec a).mp ha).2⟩

set_option maxHeartbeats 600000 in
/-- Generic testing only uses an external enumeration for the ground
model. The second poset and its separativity live in the full quotient. -/
theorem two_separative (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : Cond_order_d M B R B) (h : Two_step_d M B R B b A T W C S)
    (L : Cond_order_d M C S C) (nt : Name_d M B T) (sep : Separative_d M B R)
    (factor : ∀ U, Generic_d M B R B U → U b → ∀ Q J,
      Qval_d M B R B U A Q → Qval_d M B R B U T J →
      Separative_d (extension_l M zf B R B U) Q J) : Separative_d M C S := by
  intro x hx y hy cmp
  obtain_dep ⟨p, s, xp, sw, pb, _⟩ := (h.conditions x).mp hx
  obtain_dep ⟨q, t, yq, tw, qb, _⟩ := (h.conditions y).mp hy
  have pq : Entry_d M p q R := by
    apply sep p pb.1 q qb.1
    intro r hr rp
    obtain_dep ⟨a, ar, ax⟩ := two_step_lift_l O zf h L nt hx xp
      ⟨hr, fun eq => KP.mem_irrefl_d kp B (eq ▸ hr), rp⟩
    obtain_dep ⟨z, hz, za, zy⟩ := cmp a ax.1 ax.2.2
    obtain_dep ⟨d, v, zd, _, db, _⟩ := (h.conditions z).mp hz
    exact ⟨d, db.1, ((two_step_le_l h hz ax.1 zd ar).mp za).1.2.2,
      ((two_step_le_l h hz hy zd yq).mp zy).1.2.2⟩
  have ns : Name_d M B s := ⟨W, sw, h.closed⟩
  have nv : Name_d M B t := ⟨W, tw, h.closed⟩
  have na : Name_d M B A := ⟨W, h.root, h.closed⟩
  refine (two_step_le_l h hx hy xp yq).mpr ⟨⟨pb.1, pb.2.1, pq⟩, ?_⟩
  let ρ := rel_env_l M T s t
  have names : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nv (Fin.cases ns (fun _ => nt))
  apply forces_countable_l O zf enum onto (entry_m (.bound 1) (.bound 0) (.bound 2))
    (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ names pb.1 pb.2.1
  intro U gen gp η val
  let E := extension_l M zf B R B U
  have gq := gen.upward p q gp qb.1 pq
  have gb := gen.upward p b gp h.base pb.2.2
  obtain_dep ⟨Q, vq⟩ := name_value_l (R := R) (z := B) (U := U) na
  have fib := two_step_fiber_l O zf gen h gb vq
  apply (entry_sat_l E (extension_ext_l O zf gen) η (.bound 1) (.bound 0) (.bound 2)).mpr
  apply factor U gen gb Q (η.bound 2) vq (val 2) (η.bound 1)
    ((fib _).mpr ⟨x, p, s, hx, gp, xp, val 1⟩) (η.bound 0)
    ((fib _).mpr ⟨y, q, t, hy, gq, yq, val 0⟩)
  intro c hc cs
  obtain_dep ⟨j, r, v, jr, gr, vc, jx, _⟩ :=
    two_step_common_l O zf gen h L vq (val 2) hx hx xp xp gp gp (val 1) (val 1) hc cs cs
  obtain_dep ⟨a, ga, z, hz, wh, zj, zy⟩ :=
    fiber_common Z O h L nt hx cmp jx.1 jx.2.2 jr gen gr
  obtain_dep ⟨w, za⟩ := wh
  have nw : Name_d M B w := ⟨W, ((two_step_mem_l h za).mp hz).1, h.closed⟩
  obtain_dep ⟨d, vd⟩ := name_value_l (R := R) (z := B) (U := U) nw
  exact ⟨d, (fib _).mpr ⟨z, a, w, hz, ga, za, vd⟩,
    (rel_force_truth_l O zf gen vd vc (val 2)).mp ⟨a, ga, ((two_step_le_l h hz jx.1 za jr).mp zj).2⟩,
    (rel_force_truth_l O zf gen vd (val 0) (val 2)).mp ⟨a, ga, ((two_step_le_l h hz hy za yq).mp zy).2⟩⟩

end InfinitaryCombinatorics.CountableSupport
