import Formalizations.UniversalNull.IncreasingUnion

/-! Dynkin induction from the clopen cuts to every Borel set. Each basic cylinder is a difference of two cuts. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)

include hw py in
theoremₛ cut_induction (cc : Cuts_d M w P C) (dy : Dynkin_d pairs w P E)
    (sub : M.MemberSubset C E) (bor : Borel_d pairs w P X) : M.mem X E := by
  obtain ⟨D,hu⟩ := hull Z w P C
  have dh := hull_closed Z hu
  suffices xd : M.mem X D from ((hu _).mp xd).2 E dy sub
  apply bor.2
  refine ⟨?_,fun A ad B comp => dh.2.2.1 _ dh.1 _ ad (dh.2.1 _ ad) B comp,
    fun _ fd size _ un => hull_countable Z hw hu cc fd size un⟩
  intro U op
  obtain ⟨B,hb⟩ := book Z w P
  obtainₛ F,cut := ⟪V ∈ B | V ∈ D ∧ V ⊆ U⟫
  refine hull_countable Z hw hu cc (F := F) (fun _ vf => ((cut _).mp vf).2.1)
    (CantorMass.trans Z (CantorMass.inc Z (fun _ vf => ((cut _).mp vf).1))
      (countable_book Z hw py hb)) ?_
  intro x
  constructor
  · intro xu
    have xp := op.1 _ xu
    obtain ⟨n,hn,inside⟩ := op.2 _ xu
    obtain ⟨A,T,a,t,read⟩ := prefix_interval Z hw hn xp
    obtain ⟨V,cyl⟩ := tube Z P n x
    have e : Minus_d M T A V := by
      intro y
      rw [cyl y]
      exact ⟨fun h => (read y h.1).mp h.2,fun h =>
        ⟨t.1.1 _ h.1,(read y (t.1.1 _ h.1)).mpr h⟩⟩
    have vd := hull_diff Z hw hu cc (from_cut Z hu cc ((cc _).mpr t))
      (from_cut Z hu cc ((cc _).mpr a)) e
    refine ⟨V,(cut V).mpr ⟨(hb _).mpr (clopen_tube hn cyl),vd,?_⟩,
      (cyl x).mpr ⟨xp,agree_self _ _⟩⟩
    intro y yv
    exact inside y ((cyl _).mp yv).1 ((cyl _).mp yv).2
  rintro ⟨V,vf,xv⟩
  exact ((cut _).mp vf).2.2 _ xv

theoremₛ borel_open (op : Open_d M w P X) : Borel_d pairs w P X :=
  ⟨op.1,fun _ d => d.1 _ op⟩

theoremₛ borel_comp (bor : Borel_d pairs w P A) (cut : Minus_d M P A B) : Borel_d pairs w P B :=
  ⟨fun x h => ((cut _).mp h).1,fun I d => d.2.1 _ (bor.2 I d) _ cut⟩

include hw in
theoremₛ borel_minus (a : Borel_d pairs w P A) (b : Borel_d pairs w P B)
    (cut : Minus_d M A B X) : Borel_d pairs w P X := by
  obtainₛ Y,cy := ⟪x ∈ P | x ∉ B⟫
  apply RandomInput.borel_inter Z hw a (borel_comp Z b cy)
  intro x
  rw [cut x,cy x]
  exact ⟨fun h => ⟨h.1,a.1 x h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theoremₛ borel_union (count : card F w)
    (each : ∀ X, M.mem X F → Borel_d pairs w P X) (un : M.IsUnionOf U F) : Borel_d pairs w P U := by
  refine ⟨?_,fun I d => d.2.2 _ (fun X hx => (each _ hx).2 I d) count _ un⟩
  intro x h
  obtain ⟨X,hx,xx⟩ := (un _).mp h
  exact (each _ hx).1 _ xx

include hw in
theoremₛ borel_pair (a : Borel_d pairs w P A) (b : Borel_d pairs w P B)
    (cut : ∀ x, M.mem x X ↔ M.mem x A ∨ M.mem x B) : Borel_d pairs w P X := by
  obtainₛ F,pair := ⟪{A,B}⟫
  refine borel_union Z (ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw pair)) ?_ ?_
  · intro Y y
    rcases (pair _).mp y with rfl|rfl
    · exact a
    exact b
  intro x
  rw [cut x]
  constructor
  · rintro (e|e)
    · exact ⟨A,(pair _).mpr (.inl rfl),e⟩
    exact ⟨B,(pair _).mpr (.inr rfl),e⟩
  rintro ⟨Y,hy,xy⟩
  rcases (pair _).mp hy with rfl|rfl
  · exact .inl xy
  exact .inr xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
