import Formalizations.UniversalNull.PetalPatterns

/-! One ordinal suffices for both the chain condition and the sampler insertion. -/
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

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate Reservoir_d / reservoir_m (a S L δ R b) in M using L₀ :=
  ⟪entry_sat_l(δ,b,L) ∧ (∃ Y, entry_sat_l(δ,Y,S) ∧ ∀ x, x ∈ R ↔ x ∈ δ ∧ x ∈ Y) ∧
    ∀ A, A ⊆ δ → Formula.satisfies_cardinalLessOrEqual_iff(A,a) →
      ∃ q ∈ δ, A ⊆ q ∧ ∃ i ∈ δ, i ∉ q ∧ entry_sat_l(i,b,L) ∧
        ∃ X, entry_sat_l(i,X,S) ∧ X ⊆ δ ∧ ∀ x, x ∈ R ↔ x ∈ q ∧ x ∈ X⟫

theoremₛ petal_reservoir (hw : M.IsOmega w) (ia : M.IsInfiniteCardinal pairs w a)
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)
    (pw : pow W c) (fs : fn S c W) (fl : fn L c k)
    (size : ∀ i X, ent i X S → card X a) :
    ∃ δ R b, M.mem δ c ∧ Reservoir_d pairs a S L δ R b := by
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have ik : M.IsInfiniteCardinal pairs w k := ⟨sk.1.1,CantorMass.trans Z ia.2 ak⟩
  have rk := ZFC.cardinal_succ_regular_l pairs Z hw ia sk.1
  have rc := ZFC.cardinal_succ_regular_l pairs Z hw ik sc
  obtainₛ T,gr,rule := ⟪q,p ∈ c | repeat_sat_l(c,S,L,q,p)⟫ using pairs
  obtain_dep ⟨δ,dc,cover⟩ := reflecting_limit Z hw rk rc sk.1.2.1 sc.2.1 (R := T) (by
    intro q hq
    obtain_dep ⟨p,hp,qp,ok⟩ := repeat_patterns Z hw ia sk sc pw fs fl size hq
    exact ⟨p,hp,qp,(rule q p).mpr ⟨hq,hp,ok⟩⟩)
  obtain_dep ⟨Y,_,dy⟩ := fs.2.2 δ dc
  obtain_dep ⟨b,_,db⟩ := fl.2.2 δ dc
  obtainₛ R,root := ⟪x ∈ δ | x ∈ Y⟫
  have rd : M.MemberSubset R δ := fun x hx => ((root x).mp hx).1
  have ra := CantorMass.trans Z (inc Z (show M.MemberSubset R Y from
    fun x hx => ((root x).mp hx).2)) (size δ Y dy)
  refine ⟨δ,R,b,dc,db,⟨Y,dy,root⟩,?_⟩
  intro A sub small
  obtainₛ E,join := ⟪A ∪ R⟫
  obtain_dep ⟨q,p,qp,pd,eq,pair⟩ := cover E
    (fun x hx => ((join x).mp hx).elim (sub x) (rd x))
    (ZF.infinite_union_two_l pairs zf hw ia small ra join)
  have od := sc.1.1.mem dc
  have qd := od.transitive p pd q qp
  obtain_dep ⟨t,tb⟩ := (pairs).total R b
  have pat : Pattern_d M q S L δ t := by
    refine ⟨fun h => KP.mem_irrefl_d kp δ (od.transitive q qd δ h),Y,R,b,dy,db,tb,?_⟩
    intro x
    exact ⟨fun h => ⟨eq x ((join x).mpr (.inr h)),((root x).mp h).2⟩,
      fun h => (root x).mpr ⟨od.transitive q qd x h.1,h.2⟩⟩
  obtain_dep ⟨i,ip,⟨nq,X,R',b',ix,ib,rt,prefix'⟩,low⟩ :=
    ((rule q p).mp pair).2.2 δ dc t pat
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rt tb
  exact ⟨q,qd,fun x hx => eq x ((join x).mpr (.inl hx)),i,od.transitive p pd i ip,nq,ib,
    X,ix,fun x hx => od.transitive p pd x (low X ix x hx),prefix'⟩

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate PetalDelta_d / petalDelta_m () bound in M using L₀ :=
  ⟪∀ w a k c W S L, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(a) → Formula.satisfies_cardinalLessOrEqual_iff(w,a) →
    Ground.level_sat_l(a,k) → Formula.satisfies_isCardinalSuccessor_iff(c,k) →
    Formula.satisfies_isPowerSet_iff(W,c) →
    Formula.satisfies_isFunctionFromTo_iff(S,c,W) → Formula.satisfies_isFunctionFromTo_iff(L,c,k) →
    (∀ i X, entry_sat_l(i,X,S) → Formula.satisfies_cardinalLessOrEqual_iff(X,a)) →
      ∃ δ R b, δ ∈ c ∧ reservoir_sat_l(a,S,L,δ,R,b)⟫

def petalDelta : Sentence := ⟨petalDelta_m,petalDelta_m_freeClosed⟩

theoremₛ derives_petalDelta : Derives ZFC petalDelta := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (petalDelta_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    fun _ _ _ _ _ _ _ hw ca wa => petal_reservoir z hw ⟨ca,wa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
