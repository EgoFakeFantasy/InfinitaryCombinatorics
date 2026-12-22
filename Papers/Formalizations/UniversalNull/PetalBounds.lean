import Formalizations.UniversalNull.PreparationPlay
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! A limit of k internal stages reflecting pairs of cutoffs. We will
use the lower cutoff to separate a new petal from any existing support,
and the upper one to leave its entire support below the insertion mark. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

theoremₛ strict_bound (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
    (sub : M.MemberSubset A k) (small : card A a) : ∃ i, M.mem i k ∧ M.MemberSubset A i := by
  obtain_dep ⟨j,hj,bound⟩ := (ZF.small_subset_bounded_l pairs zf reg sub ak small).exists_bound
  obtain_dep ⟨i,hi,ji⟩ := reg.isLimitOrdinal.2.2 j hj
  exact ⟨i,hi,fun x hx => (bound x hx).elim (fun eq => eq.symm ▸ ji)
    (fun h => (reg.1.1.mem hi).transitive j ji x h)⟩

theoremₛ range_below (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
    (small : card A a) (ff : fn f A k) :
    ∃ i, M.mem i k ∧ ∀ x j, ent x j f → M.mem j i := by
  obtainₛ Y,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset Y k := fun j hj =>
    ((ran j).mp hj).elim fun _ xj => ff.output_mem_of_pairMember xj
  obtain_dep ⟨i,hi,yi⟩ := strict_bound Z reg ak sub (CantorMass.trans Z (family_size Z ff ran) small)
  exact ⟨i,hi,fun x j xj => yi j ((ran j).mpr ⟨x,xj⟩)⟩

section
variable (M : Structure.{u})
set_predicate Beyond_d / beyond_m (p s R c) bound in M :=
  ⟪p ∈ c ∧ ∃ q ∈ p, entry_sat_l(q,p,R) ∧ ∀ i x, entry_sat_l(i,x,s) → x ∈ q⟫
set_predicate Reaches_d / reaches_m (i x s) bound in M :=
  ⟪∃ p, entry_sat_l(i,p,s) ∧ x ∈ p⟫
end

theoremₛ reach_small (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k) (small : card A a)
    (reach : ∀ x, M.mem x A → ∃ i, M.mem i k ∧ Reaches_d M i x s) :
    ∃ j, M.mem j k ∧ ∀ x, M.mem x A → ∃ i, M.mem i j ∧ Reaches_d M i x s := by
  let ρ := (Definable.nilEnv s).push s
  let φ : BinarySchema 1 := {code := closedₛ[reaches_m_freeClosed] reaches_m}
  have read x i : φ.denote ρ x i ↔ Reaches_d M i x s :=
    readₛ reaches_sat_l M Z.1 ((ρ.push x).push i)
  obtain_dep ⟨f,ff,get⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := k) (by
    intro x hx
    obtain_dep ⟨i,hi,hit⟩ := reach x hx
    exact ⟨i,hi,(read x i).mpr hit⟩)
  obtain_dep ⟨j,hj,above⟩ := range_below Z reg ak small ff
  refine ⟨j,hj,?_⟩
  intro x hx
  obtain_dep ⟨i,_,xi⟩ := ff.2.2 x hx
  exact ⟨i,above x i xi,(read x i).mp (get x i xi)⟩

theoremₛ reflecting_limit (hw : M.IsOmega w)
    (rk : M.IsRegularCardinal pairs k) (rc : M.IsRegularCardinal pairs c)
    (ak : M.mem a k) (kc : M.mem k c)
    (step : ∀ q, M.mem q c → ∃ p, M.mem p c ∧ M.mem q p ∧ ent q p R) :
    ∃ δ, M.mem δ c ∧ ∀ A, M.MemberSubset A δ → card A a →
      ∃ q p, M.mem q p ∧ M.mem p δ ∧ M.MemberSubset A q ∧ ent q p R := by
  let ρ := ((Definable.nilEnv c).push c).push R
  let φ : BinarySchema 2 := {code := closedₛ[beyond_m_freeClosed] beyond_m}
  have read s p : φ.denote ρ s p ↔ Beyond_d M p s R c :=
    readₛ beyond_sat_l M Z.1 ((ρ.push s).push p)
  have play {s i} (h : M.IsRecursiveSequence pairs (φ.denote ρ) s i) :
      fn s i c ∧ ∀ j p, ent j p s →
        ∃ q, M.mem q p ∧ ent q p R ∧ ∀ l x, M.mem l j → ent l x s → M.mem x q := by
    have prev j p (jp : ent j p s) : M.mem p c ∧
        ∃ q, M.mem q p ∧ ent q p R ∧ ∀ l x, M.mem l j → ent l x s → M.mem x q := by
      obtain_dep ⟨v,cut,go⟩ := h.2 j ((h.1.2.2 j).mpr ⟨p,jp⟩) p jp
      obtain_dep ⟨pc,q,qp,qr,old⟩ := (read v p).mp go
      exact ⟨pc,q,qp,qr,fun l x lj lx => old l x ((cut.2 l x).mpr ⟨lj,lx⟩)⟩
    refine ⟨⟨h.1.2.1,h.1.2.2,?_⟩,fun j p jp => (prev j p jp).2⟩
    intro j hj
    obtain_dep ⟨p,jp⟩ := (h.1.2.2 j).mp hj
    exact ⟨p,(prev j p jp).1,jp⟩
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw rk.1.1 φ ρ (by
    intro i v hi hv
    obtain_dep ⟨q,qc,old⟩ := range_below Z rc kc (inc Z (rk.1.1.transitive.memberSubset hi))
      (play hv).1
    obtain_dep ⟨p,pc,qp,r⟩ := step q qc
    exact ⟨p,(read v p).mpr ⟨pc,q,qp,r,old⟩⟩)
  obtain ⟨ff,advance⟩ := play hs
  obtainₛ E,ran := ⟪ranₛ(s)⟫
  obtainₛ δ,un := ⟪⋃E⟫
  have ec : M.MemberSubset E c := fun p hp =>
    ((ran p).mp hp).elim fun _ ip => ff.output_mem_of_pairMember ip
  have lim := Structure.IsOrdinal.of_union kp un fun p hp => rc.1.1.mem (ec p hp)
  obtain_dep ⟨b,bc,ub⟩ := strict_bound Z rc kc ec (family_size Z ff ran)
  have db : M.MemberSubset δ b := by
    intro x hx
    obtain_dep ⟨p,pe,xp⟩ := (un x).mp hx
    exact (rc.1.1.mem bc).transitive p (ub p pe) x xp
  have dc : M.mem δ c := by
    rcases KP.ordinal_trichotomy_l kp lim (rc.1.1.mem bc) with eq | lt | gt
    · exact eq.symm ▸ bc
    · exact rc.1.1.transitive b bc δ lt
    exact (KP.mem_irrefl_d kp b (db b gt)).elim
  refine ⟨δ,dc,?_⟩
  intro A sub small
  obtain_dep ⟨j,hj,hit⟩ := reach_small Z rk ak small (s := s) (by
    intro x hx
    obtain_dep ⟨p,hp,xp⟩ := (un x).mp (sub x hx)
    obtain_dep ⟨i,ip⟩ := (ran p).mp hp
    exact ⟨i,ff.input_mem_of_pairMember ip,p,ip,xp⟩)
  obtain_dep ⟨p,pc,jp⟩ := ff.2.2 j hj
  obtain_dep ⟨q,qp,qr,old⟩ := advance j p jp
  obtain_dep ⟨l,hl,jl⟩ := rk.isLimitOrdinal.2.2 j hj
  obtain_dep ⟨r,rc',lr⟩ := ff.2.2 l hl
  obtain_dep ⟨u,ur,_,late⟩ := advance l r lr
  have pd := (un p).mpr ⟨r,(ran r).mpr ⟨l,lr⟩,(rc.1.1.mem rc').transitive u ur p (late j p jl jp)⟩
  refine ⟨q,p,qp,pd,?_,qr⟩
  intro x hx
  obtain_dep ⟨i,ij,v,iv,xv⟩ := hit x hx
  exact ((rc.1.1.mem pc).mem qp).transitive v (old i v ij iv) x xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
