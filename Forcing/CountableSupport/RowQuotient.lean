import FamilyReading

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {α B R b D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- Work with actual old conditions whose projection lies in the
generic. This presentation does not quotient by forcing equivalence. -/
def Active (M : Structure.{u}) (B D V : M.Domain) (U : M.Domain → Prop) (p : M.Domain) : Prop :=
  M.mem p D ∧ ∀ a, M.mem a B → Entry_d M p a V → U a

theorem active_iff (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U) {p a} (hp : M.mem p D) (ha : M.mem a B)
    (rest : M.IsRestrictionOf pairs a p α) : Active M B D V U p ↔ U a := by
  refine ⟨fun h => h.2 a ha (link.below p a hp rest), fun h => ⟨hp, ?_⟩⟩
  intro s hs ps
  have self : M.IsRestrictionOf pairs s s α := ⟨(link.rows s hs).graph,
    fun i t => ⟨fun it => ⟨(link.rows s hs).domain i t it, it⟩, And.right⟩⟩
  exact gen.upward a s h hs (link.mono p s a s hp (link.mem s hs) rest self ps)

/-- Every ground dense set is dense in the quotient, below every
active condition. Splicing rules out the incompatible branch. -/
theorem dense (row : Row_stage_d M α B R b) (L : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    {E p} (set : Dense_set_d M D V D E) (hp : Active M B D V U p) :
    ∃ s, Active M B D V U s ∧ Entry_d M s p V ∧ M.mem s E := by
  obtain_dep ⟨a, ha, rest⟩ := link.restrict p hp.1
  have ga := (active_iff Z link gen hp.1 ha rest).mp hp
  obtain_dep ⟨T, proj⟩ := prj_set_exists_l zf B R D V E p
  have total := row_prj_dense_l zf row L link set hp.1 proj
  obtain_dep ⟨u, gu, ut⟩ := gen.meets a ga T (fun v h => total.2 v h.1 h.2.1)
  have ub := proj.1 u ut
  rcases ((proj.2 u ub).mp ut).2 with no | ⟨s, sd, se, sp, proj'⟩
  · obtain_dep ⟨c, gc, ca, cu⟩ := gen.directed a u ga gu
    have cb := (gen.proper c gc).1
    obtain_dep ⟨r, splice⟩ := row_splice_exists_l M zf α c p
    obtain ⟨rd, rp, rc⟩ := link.splice p a c r hp.1 rest cb ca splice
    have ru := L.trans r c u rd (link.mem c cb) (link.mem u ub) rc ((link.order c u cb ub).mpr cu)
    exact (no ⟨r, ⟨rd, fun h => KP.mem_irrefl_d kp D (h ▸ rd), ru⟩, rp⟩).elim
  exact ⟨s, ⟨sd, fun x hx sx => gen.upward u x gu hx (proj' x hx sx)⟩, sp, se⟩

variable (M : Structure.{u}) in
set_predicate Accepted_d / accepted_m (B V G p) in M :=
  ⟪∀ a ∈ B, entry_sat_l(p, a, V) → a ∈ G⟫

/-- Construct the whole quotient inside the prefix extension. -/
theorem carrier (row : Row_stage_d M α B R b) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (D V : M.Domain) :
    ∃ Q : (later).Domain, ∀ y, y ∈ Q ↔ ∃ p, Active M B D V U p ∧ e p = y := by
  obtain_dep ⟨τ, name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G, gv⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name gv e chk
  have ez := preserves_zfc_l row.order Z gen
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  let η := (((Definable.nilEnv G).push (e B)).push (e V)).push G
  let φ : UnarySchema 3 := { code := closedₛ accepted_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Q, sep⟩ := ZF.separation_exists_d (ZFC.models_zf_l ez) φ η (e D)
  refine ⟨Q, fun y => ?_⟩
  have accept : φ.denote η y ↔ Accepted_d (later) (e B) (e V) G y :=
    readₛ accepted_sat_l (later) ez.1 (η.push y) (.bound 3) (.bound 2) (.bound 1) .newest
  refine ((sep y).trans (and_congr Iff.rfl accept)).trans ?_
  constructor
  · rintro ⟨yd, ok⟩
    obtain ⟨p, hp, rfl⟩ := (full D y).mp yd
    refine ⟨p, ⟨hp, fun a ha pa => ?_⟩, rfl⟩
    obtain ⟨s, gs, eq⟩ := (filter _).mp (ok _ ((full B _).mpr ⟨a, ha, rfl⟩) ((edge p a V).mp pa))
    exact inj eq ▸ gs
  rintro ⟨p, hp, rfl⟩
  refine ⟨(full D _).mpr ⟨p, hp.1, rfl⟩, fun x hx px => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (full B x).mp hx
  exact (filter _).mpr ⟨a, hp.2 a ha ((edge p a V).mpr px), rfl⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
