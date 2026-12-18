import SlalomQuotient

/-! Reflect the entire sequence of finite requests back to a single cone. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

variable (M : Structure.{u}) in
set_predicate Live_d / live_m (ω B D V H q g) in M :=
  ⟪∀ t ∈ B, cmp_sat_l(D,V,D,q,t) → ∀ k ∈ ω, ∃ r ∈ D,
    entry_sat_l(r,q,V) ∧ entry_sat_l(r,t,V) ∧ hit_sat_l(H,k,r,g)⟫

variable (M : Structure.{u}) in
set_predicate Initial_d / initial_m (V H p g k r) in M :=
  ⟪entry_sat_l(r,p,V) ∧ hit_sat_l(H,k,r,g)⟫

/-- Densely below p there is a ground predictor that works for
every finite length and every compatible condition of the prefix. -/
theoremₛ live_dense (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (row : Row_stage_d M α B R b)
    (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (before : ∀ G, Generic_d M B R B G → atRow B R G)
    (pred : Predictors pairs ω A₀ u₀ W Y₀ H) (T : Table M ω D V H) (hp : M.mem p D) :
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧ ∃ g, M.mem g W ∧ Live_d M ω B D V H q g := by
  obtain_dep ⟨a,ha,rest⟩ := link.restrict p hp
  obtain_dep ⟨G,gen,ga⟩ := internal_generic_l row.order enum onto ha
    (fun h => KP.mem_irrefl_d kp B (h ▸ ha))
  have active := (active_iff Z link gen hp ha rest).mpr ga
  obtain_dep ⟨g,hg,hit⟩ := predict_active Z hw row O link gen (before G gen) pred T active
  let η := ((((Definable.nilEnv V).push V).push H).push p).push g
  let φ : BinarySchema 4 := {
    code := closedₛ initial_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k r : φ.denote η k r ↔ Initial_d M V H p g k r :=
    readₛ initial_sat_l M Z.1 ((η.push k).push r) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨s,gs,yes⟩ := Bounding.reflect_family Z φ η read row O link gen hit
  obtain_dep ⟨u,gu,ua,us⟩ := gen.directed a s ga gs
  have hu := (gen.proper u gu).1
  obtain_dep ⟨q,splice⟩ := row_splice_exists_l M zf α u p
  obtain ⟨hq,qp,qu⟩ := link.splice p a u q hp rest hu ua splice
  refine ⟨q,hq,qp,g,hg,?_⟩
  rintro t ht ⟨d,hd,dt⟩ k hk
  obtain_dep ⟨v,hv,vd⟩ := link.restrict d hd.1
  have vu := Bounding.project_le Z link hd.1 vd hu (O.trans d q u hd.1 hq (link.mem u hu) hd.2.2 qu)
  have vt := Bounding.project_le Z link hd.1 vd ht dt
  obtain_dep ⟨r,hr,⟨rp,good⟩,c,hc,cv⟩ := yes v hv
    (row.order.trans v u s hv hu (gen.proper s gs).1 vu us) k hk
  have low x (hx : M.mem x B) (vx : Entry_d M v x R) :=
    O.trans c v x hc.1 (link.mem v hv) (link.mem x hx) cv ((link.order v x hv hx).mpr vx)
  have cp := O.trans c r p hc.1 hr hp hc.2.2 rp
  exact ⟨c,hc.1,link.splice_glb p a u q c hp rest hu ua splice hc.1 cp (low u hu vu),
    low t ht vt,hit_down T hr hc.1 hc.2.2 good⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
