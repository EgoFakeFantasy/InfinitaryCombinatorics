import BoundQuotient

/-! A ground prediction at a cut, uniform over the compatible prefix conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

theoremₛ project_le (link : Row_link_d pairs α B R D V) (hp : M.mem p D)
    (rest : M.IsRestrictionOf pairs a p α) (ht : M.mem s B)
    (ps : Entry_d M p s V) : Entry_d M a s R :=
  link.mono p s a s hp (link.mem s ht) rest
    ⟨(link.rows s ht).graph,fun i x =>
      ⟨fun ix => ⟨(link.rows s ht).domain i x ix,ix⟩,And.right⟩⟩ ps

theoremₛ compatible (O : Cond_order_d M D V D) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B U) (active : Active M B D V U p) (us : U s) :
    Cmp_d M D V D p s := by
  obtain_dep ⟨a,ha,rest⟩ := link.restrict p active.1
  obtain_dep ⟨t,ut,ta,ts⟩ := gen.directed a s ((active_iff Z link gen active.1 ha rest).mp active) us
  have ht := (gen.proper t ut).1
  have hs := (gen.proper s us).1
  obtain_dep ⟨r,splice⟩ := row_splice_exists_l M zf α t p
  obtain ⟨hr,rp,rt⟩ := link.splice p a t r active.1 rest ht ta splice
  exact ⟨r,⟨hr,fun e => KP.mem_irrefl_d kp D (e ▸ hr),rp⟩,
    O.trans r t s hr (link.mem t ht) (link.mem s hs) rt ((link.order t s ht hs).mpr ts)⟩

variable (M : Structure.{u}) in
set_predicate Miss_d / miss_m (ω D V J s) in M :=
  ⟪∃ k ∈ ω, ¬ ∃ p ∈ D, entry_sat_l(k,p,J) ∧ cmp_sat_l(D,V,D,p,s)⟫

/-- Simultaneous reflection of a family of open requirements.
The generic decides the *existence* of a missing index. Intersecting
infinitely many open dense sets would give a different statement. -/
theoremₛ reflect_family {m} (φ : BinarySchema m) (ρ : Env M m)
    {P : M.Domain → M.Domain → Prop} (read : ∀ i x, φ.denote ρ i x ↔ P i x)
    (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V) (gen : Generic_d M B R B U)
    (yes : ∀ i, M.mem i ω → ∃ p, Active M B D V U p ∧ P i p) :
    ∃ a, U a ∧ ∀ t, M.mem t B → Entry_d M t a R →
      ∀ i, M.mem i ω → ∃ p, M.mem p D ∧ P i p ∧ Cmp_d M D V D p t := by
  obtain_dep ⟨J,_,graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ D ω
  let η := ((((Definable.nilEnv J).push ω).push D).push V).push J
  let ψ : UnarySchema 4 := {
    code := closedₛ miss_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have bad s : ψ.denote η s ↔ Miss_d M ω D V J s :=
    readₛ miss_sat_l M Z.1 (η.push s) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  rcases generic_decide_l row.order zf gen ⟨4,ψ,η,bad⟩ with ⟨s,us,i,hi,no⟩ | ⟨a,ua,neg⟩
  · obtain_dep ⟨p,active,h⟩ := yes i hi
    exact (no ⟨p,active.1,(graph i p).mpr ⟨hi,active.1,(read i p).mpr h⟩,
      compatible Z O link gen active us⟩).elim
  refine ⟨a,ua,?_⟩
  intro t ht ta i hi
  apply Classical.byContradiction
  intro no
  refine neg t ⟨ht,fun e => KP.mem_irrefl_d kp B (e ▸ ht),ta⟩ ⟨i,hi,?_⟩
  rintro ⟨p,hp,ip,cmp⟩
  exact no ⟨p,hp,(read i p).mp ((graph i p).mp ip).2.2,cmp⟩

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
    (T : Table M ω D V H) (hp : M.mem p D) :
    ∃ q, M.mem q D ∧ Entry_d M q p V ∧ ∃ g, M.mem g W ∧ Live_d M ω B D V H q g := by
  obtain_dep ⟨a,ha,rest⟩ := link.restrict p hp
  obtain_dep ⟨G,gen,ga⟩ := internal_generic_l row.order enum onto ha
    (fun h => KP.mem_irrefl_d kp B (h ▸ ha))
  have active := (active_iff Z link gen hp ha rest).mpr ga
  obtain_dep ⟨g,hg,hit⟩ := predict_active Z hw row O link gen (before G gen) T active
  let η := ((((Definable.nilEnv V).push V).push H).push p).push g
  let φ : BinarySchema 4 := {
    code := closedₛ initial_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k r : φ.denote η k r ↔ Initial_d M V H p g k r :=
    readₛ initial_sat_l M Z.1 ((η.push k).push r) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨s,gs,yes⟩ := reflect_family Z φ η read row O link gen hit
  obtain_dep ⟨u,gu,ua,us⟩ := gen.directed a s ga gs
  have hu := (gen.proper u gu).1
  obtain_dep ⟨q,splice⟩ := row_splice_exists_l M zf α u p
  obtain ⟨hq,qp,qu⟩ := link.splice p a u q hp rest hu ua splice
  refine ⟨q,hq,qp,g,hg,?_⟩
  rintro t ht ⟨d,hd,dt⟩ k hk
  obtain_dep ⟨v,hv,vd⟩ := link.restrict d hd.1
  have vu := project_le Z link hd.1 vd hu (O.trans d q u hd.1 hq (link.mem u hu) hd.2.2 qu)
  have vt := project_le Z link hd.1 vd ht dt
  obtain_dep ⟨r,hr,⟨rp,good⟩,c,hc,cv⟩ := yes v hv
    (row.order.trans v u s hv hu (gen.proper s gs).1 vu us) k hk
  have low x (hx : M.mem x B) (vx : Entry_d M v x R) :=
    O.trans c v x hc.1 (link.mem v hv) (link.mem x hx) cv ((link.order v x hv hx).mpr vx)
  have cp := O.trans c r p hc.1 hr hp hc.2.2 rp
  exact ⟨c,hc.1,link.splice_glb p a u q c hp rest hu ua splice hc.1 cp (low u hu vu),
    low t ht vt,T.hit hr hc.1 hc.2.2 good⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
