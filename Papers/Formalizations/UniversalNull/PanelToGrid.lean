import Formalizations.UniversalNull.GridState

/-! A ground-model grid with an actual second-coordinate projection.
The probability on its completed fibre is forced by the very same order
and with the same generic name used to sample the first coordinate. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate ValuedGrid_d / valuedGrid_m (w A R B S z U b) in M using K₀ :=
  ⟪∃ D V E J I T p q C H h k l m g,
    positivePart_sat_l(A,R,z,D,V) ∧ positivePart_sat_l(B,S,z,E,J) ∧
    positivePart_sat_l(U,S,z,I,T) ∧ cond_order_sat_l(D,V,D) ∧
    cond_order_sat_l(E,J,E) ∧ cond_order_sat_l(I,T,I) ∧ b ∈ E ∧
    projection_sat_l(D,V,I,T,p) ∧ projection_sat_l(E,J,I,T,q) ∧
    (∀ a i, entry_sat_l(a,i,p) ↔ a ∈ D ∧ ceiling_sat_l(R,U,a,i)) ∧
    (∀ a i, entry_sat_l(a,i,q) ↔ a ∈ E ∧ ceiling_sat_l(S,U,a,i)) ∧
    grid_sat_l(D,V,E,J,p,q,C,H) ∧ cond_order_sat_l(C,H,C) ∧
    projection_sat_l(C,H,E,J,h) ∧ (∀ c y, entry_sat_l(c,y,h) ↔ c ∈ C ∧ ∃ x, kpair_sat_l(c,x,y)) ∧
    check_sat_l(b,w,k) ∧ check_sat_l(b,C,l) ∧ check_sat_l(b,H,m) ∧ gname_sat_l(E,b,g) ∧
    force_all_anchor_sat_l[⟨gridState_m (.bound 3) (.bound 2) (.bound 1) .newest,
      gridState_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩] (rowₛ[g,m,l,k],E,J,E)⟫

set_predicate PanelToGrid_d / panelToGrid_m () bound in M using K₀ :=
  ⟪∀ w A R B S z U b G K, Formula.satisfies_isOmega_iff(w) →
    BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    (∀ y ∈ B, entry_sat_l(y,b,S)) → shared_sat_l(A,R,B,S,z,b,U) →
    action_sat_l(A,R,G,U) → action_sat_l(B,S,K,U) →
    forcesPanel_sat_l(w,A,R,z,U,B,S,b) → ValuedGrid_d(w,A,R,B,S,z,U,b)⟫
end

theoremₛ panel_to_grid_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    PanelToGrid_d pairs := by
  intro w A R B S z U b G K hw left right high shared act act' forced
  obtain_dep ⟨E,J,k,l,m,n,r,g,pos',oe,be,ck,cl,cm,cn,cr,ng,all⟩ := forced
  have zu := (act.2.2.2.2 z).mpr ⟨left.bot_mem,fun a ha => (auto_agrees Z left act ha).2.1⟩
  obtain_dep ⟨I,T,base⟩ := positive_part Z U S z
  have oi := part_order Z right shared.2.1 base
  have common : PositivePart_d M U R z I T := by
    refine ⟨base.1,?_⟩
    intro x y
    exact (base.2 x y).trans (and_congr_right fun hx => and_congr_right fun hy =>
      (shared_order Z left right shared ((base.1 x).mp hx).1 ((base.1 y).mp hy).1).symm)
  obtain_dep ⟨D,V,pos⟩ := positive_part Z A R z
  have od := part_order Z left (fun _ h => h) pos
  obtain_dep ⟨p,proj,lp⟩ := fixed_projection Z left act pos common
  obtain_dep ⟨q,proj',rp⟩ := fixed_projection Z right act' pos' base
  obtain_dep ⟨C,H,grid⟩ := make_grid Z D V E J p q
  obtain_dep ⟨h,ph,graph⟩ := second Z proj proj' grid
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf be C
  obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M zf be H
  refine ⟨D,V,E,J,I,T,p,q,C,H,h,k,s,t,g,pos,pos',base,od,oe,oi,be,proj,proj',lp,rp,grid,
    Insertion.order Z grid od oe,ph,graph,ck,cs,ct,ng,?_⟩
  intro d hd ne
  let ρ : Env M 4 := ⟨Surface.sp_cons g (Surface.sp_cons t (Surface.sp_cons s
    (Surface.sp_cons k Fin.elim0))),fun _ => E⟩
  have nk := check_name_l M (check_range_l M zf) be ck
  have names : ∀ i, Name_d M E (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases nt (Fin.cases ns (Fin.cases nk (fun i => Fin.elim0 i))))
  apply forces_countable_l oe zf enum onto (gridState_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (gridState_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ names hd ne
  intro Ω gen gd ξ val
  have gb := lift_hit Z right pos' gen gd ((pos'.1 b).mp be).1 (high d ((pos'.1 d).mp hd).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l oe zf gen gb
  have ez := preserves_zfc_l oe Z gen
  let N := extension_l M zf E J E Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  have read := gname_value_l zf oe gen ng (val 0) e chk
  let σ : Env M 6 := ⟨Surface.sp_cons g (Surface.sp_cons r (Surface.sp_cons n
    (Surface.sp_cons m (Surface.sp_cons l (Surface.sp_cons k Fin.elim0))))),fun _ => E⟩
  let η : Env N 6 := ⟨Surface.sp_cons (ξ.bound 0) (Surface.sp_cons (e U) (Surface.sp_cons (e z)
    (Surface.sp_cons (e R) (Surface.sp_cons (e A) (Surface.sp_cons (e w) Fin.elim0))))),fun _ => e E⟩
  have values : ∀ i, Qval_d M E J E Ω (σ.bound i) (η.bound i) := Fin.cases (val 0)
    (Fin.cases (chk U r cr) (Fin.cases (chk z n cn) (Fin.cases (chk R m cm)
      (Fin.cases (chk A l cl) (Fin.cases (chk w k ck) (fun i => Fin.elim0 i))))))
  have sat := (forcing_closed_truth_l zf oe gen
    (sampledQuotient_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (sampledQuotient_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) σ η values).mp
      ⟨d,gd,all d hd ne⟩
  have sample : SampledQuotient_d pair (e w) (e A) (e R) (e z) (e U) (ξ.bound 0) :=
    (sampledQuotient_sat_l pair ez.1 (ZFC.models_zf_l ez) η (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  apply (gridState_sat_l pair ez.1 (ZFC.models_zf_l ez) ξ (.bound 3) (.bound 2) (.bound 1) .newest).mpr
  change GridState_d pair (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ew : ξ.bound 3 = e w := qval_unique_l (val 3) (chk w k ck)
  have ec : ξ.bound 2 = e C := qval_unique_l (val 2) (chk C s cs)
  have eh : ξ.bound 1 = e H := qval_unique_l (val 1) (chk H t ct)
  rw [ew,ec,eh]
  exact checked_grid_state Z ez e inj full read hw left right zu shared.1 shared.2.1 pos pos'
    base od oe oi proj proj' lp rp grid gen sample

def panelToGrid : Sentence := ⟨panelToGrid_m,panelToGrid_m_freeClosed⟩

theoremₛ derives_panelToGrid : Derives ZFC panelToGrid := by
  apply Values.derive_on_countable_grounds
  intro N Z' enum onto η
  let K₀ := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
  exact (panelToGrid_sat_l K₀ Z'.1 η).mpr
    (panel_to_grid_in_model Z' enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
