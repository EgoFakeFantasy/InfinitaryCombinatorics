import Formalizations.UniversalNull.MatchParts

/-! A dyadic half test on a clopen region. The exceptional set can be
arbitrarily small. The tested set itself can be arbitrary. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate HalfAt_d / halfAt_m (w P U s i) in M using I₀ :=
  ⟪∃ V X Y, CantorMass.error_sat_l(w,P,i,V) ∧
    CantorMass.clopen_sat_l(w,P,X) ∧ CantorMass.clopen_sat_l(w,P,Y) ∧
    twoParts_sat_l(U,X,Y) ∧ fits_sat_l(w,X,Y) ∧ ∀ x ∈ s, x ∈ U → x ∉ V → x ∈ X⟫
set_predicate AtMostHalf_d / atMostHalf_m (w P U s) in M using I₀ :=
  ⟪∀ i ∈ w, HalfAt_d(w,P,U,s,i)⟫
end

theoremₛ part_transpose (uv : TwoParts_d M U A B) (ax : TwoParts_d M A X₀ Y₀)
    (bx : TwoParts_d M B X₁ Y₁)
    (e : ∀ x, M.mem x X ↔ M.mem x X₀ ∨ M.mem x X₁)
    (d : ∀ x, M.mem x Y ↔ M.mem x Y₀ ∨ M.mem x Y₁) :
    TwoParts_d M X X₀ X₁ ∧ TwoParts_d M Y Y₀ Y₁ ∧ TwoParts_d M U X Y := by
  refine ⟨⟨e,fun x a b => uv.2 x ((ax.1 x).mpr (.inl a)) ((bx.1 x).mpr (.inl b))⟩,
    ⟨d,fun x a b => uv.2 x ((ax.1 x).mpr (.inr a)) ((bx.1 x).mpr (.inr b))⟩,?_,?_⟩
  · intro x
    rw [uv.1 x,ax.1 x,bx.1 x,e x,d x]
    exact ⟨fun h => h.elim (Or.imp Or.inl Or.inl) (Or.imp Or.inr Or.inr),
      fun h => h.elim (Or.imp Or.inl Or.inl) (Or.imp Or.inr Or.inr)⟩
  intro x hx hy
  rcases (e x).mp hx with a|b <;> rcases (d x).mp hy with c|d
  · exact ax.2 x a c
  · exact uv.2 x ((ax.1 x).mpr (.inl a)) ((bx.1 x).mpr (.inr d))
  · exact uv.2 x ((ax.1 x).mpr (.inr c)) ((bx.1 x).mpr (.inl b))
  exact bx.2 x b d

theoremₛ half_at_weaken (small : HalfAt_d pairs w P U s j) (ij : M.MemberSubset i j) :
    HalfAt_d pairs w P U s i := by
  obtain_dep ⟨V,X,Y,err,cl⟩ := small
  exact ⟨V,X,Y,error_weaken Z err ij,cl⟩

theoremₛ half_subset (small : AtMostHalf_d pairs w P U s)
    (sub : ∀ x, M.mem x t → M.mem x U → M.mem x s) : AtMostHalf_d pairs w P U t := by
  intro i hi
  obtain_dep ⟨V,X,Y,err,cx,cy,parts,fit,cov⟩ := small i hi
  exact ⟨V,X,Y,err,cx,cy,parts,fit,fun x hx xu => cov x (sub x hx xu) xu⟩

include hw py in
theoremₛ half_add (part : TwoParts_d M U A B) (one : AtMostHalf_d pairs w P A s)
    (two : AtMostHalf_d pairs w P B s) : AtMostHalf_d pairs w P U s := by
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨V₀,X₀,Y₀,e₀,c₀,d₀,p₀,f₀,t₀⟩ := one j hj
  obtain_dep ⟨V₁,X₁,Y₁,e₁,c₁,d₁,p₁,f₁,t₁⟩ := two j hj
  obtain_dep ⟨V,err,un⟩ := error_add Z hw py hj sj.predecessor_mem e₀ e₁
  obtainₛ X,ux := ⟪X₀ ∪ X₁⟫
  obtainₛ Y,uy := ⟪Y₀ ∪ Y₁⟫
  obtain ⟨xx,yy,xy⟩ := part_transpose part p₀ p₁ ux uy
  refine ⟨V,X,Y,err,clopen_union Z hw c₀ c₁ ux,clopen_union Z hw d₀ d₁ uy,xy,
    fits_add Z hw xx yy f₀ f₁,?_⟩
  intro x hx xu off
  exact (ux x).mpr (((part.1 x).mp xu).imp
    (fun h => t₀ x hx h (fun a => off ((un x).mpr (.inl a))))
    (fun h => t₁ x hx h (fun a => off ((un x).mpr (.inr a)))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
