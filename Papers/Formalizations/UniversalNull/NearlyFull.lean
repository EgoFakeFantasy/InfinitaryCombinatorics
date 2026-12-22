import Formalizations.UniversalNull.BitMarkov

/-! Clopen cores in a conull open set, and the cost of at most one small piece per horizontal word. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate NearlyFull_d / nearlyFull_m (w P r X) in M using I₀ :=
  ⟪CantorMass.clopen_sat_l(w,P,X) ∧
    ∃ Y, (∀ y, y ∈ Y ↔ y ∈ P ∧ y ∉ X) ∧ CantorMass.tiny_sat_l(w,r,Y)⟫

theoremₛ nearly_full_book (w P r : M.Domain) :
    ∃ H, ∀ X, M.mem X H ↔ NearlyFull_d pairs w P r X := by
  obtainₛ H,cut := ⟪X ∈ 𝒫(P) | nearlyFull_sat_l(w,P,r,X)⟫ using pairs
  exact ⟨H,fun X => (cut X).trans ⟨And.right,fun e => ⟨e.1.1,e⟩⟩⟩

include hw py in
theoremₛ conull_clopen (op : CantorMass.Open_d M w P B)
    (comp : ∀ x, M.mem x D ↔ M.mem x P ∧ ¬ M.mem x B)
    (nu : Null_d pairs w P D) (hr : M.mem r w) :
    ∃ C, NearlyFull_d pairs w P r C ∧ M.MemberSubset C B := by
  obtain_dep ⟨E,oe,light,sub⟩ := nu.2 r hr
  obtainₛ R,rel,read := ⟪n,x ∈ P | CantorMass.either_sat_l(P,B,E,n,x)⟫ using pairs
  have nw {n} (hn : M.mem n w) := (py n).mpr ((hw.isOrdinal kp).transitive.memberSubset hn)
  obtain_dep ⟨m,hm,bound⟩ := sweep Z hw py (full hw P) (H := R) (by
    intro x hx
    by_cases xb : M.mem x B
    · obtain_dep ⟨n,hn,box⟩ := op.2 x xb
      exact ⟨n,hn,n,hn,fun y hy xy => (read _ _).mpr
        ⟨nw hn,hy,.inl (fun z hz yz => box z hz (link xy yz))⟩⟩
    obtain_dep ⟨n,hn,box⟩ := oe.2 x (sub x ((comp x).mpr ⟨hx,xb⟩))
    exact ⟨n,hn,n,hn,fun y hy xy => (read _ _).mpr
      ⟨nw hn,hy,.inr (fun z hz yz => box z hz (link xy yz))⟩⟩)
  obtain_dep ⟨C,c⟩ := layer Z P B m
  obtainₛ Y,cut := ⟪x ∈ P | x ∉ C⟫
  have cc := clopen_layer hm c
  refine ⟨C,⟨cc,Y,cut,light Y (clopen_diff Z hw (full hw P) cc cut) ?_⟩,layer_sub c⟩
  intro x hx
  obtain ⟨xp,out⟩ := (cut x).mp hx
  obtain_dep ⟨n,hn,nx⟩ := bound x xp
  rcases ((read _ _).mp nx).2.2 with h | h
  · have nm := ((hw.isOrdinal kp).mem hm).transitive.memberSubset hn
    exact (out ((c x).mpr ⟨xp,fun y hy eq => h y hy (trim nm eq)⟩)).elim
  exact h x xp (agree_self _ _)

include hw py in
theoremₛ sum_slices (hn : M.mem n w) (hr : M.mem r w) (sum : plus m n r)
    (pu : pow U n) (le : card I U)
    (small : ∀ X, M.mem X I → Tiny_d pairs w m X)
    (cover : ∀ z, M.mem z V → ∃ X, M.mem X I ∧ M.mem z X) :
    Tiny_d pairs w r V := by
  obtainₛ D,pd := ⟪𝒫(r)⟫
  obtainₛ E,pe := ⟪𝒫(m)⟫
  obtainₛ J,id' := ⟪I × D⟫ using pairs
  obtainₛ L,ud := ⟪U × D⟫ using pairs
  have fi : fin I := by
    obtain_dep ⟨s,hs,us⟩ := small_words Z hw hn pu
    exact ⟨s,hs,trans Z le us⟩
  have je := trans Z (product Z id' ud le (refl Z D))
    (Prefix.power_count Z hw py hn hr sum pu pd pe ud).1
  exact ⟨D,pd,cost_union Z hw fi (small_words Z hw hr pd) id'
    (fun X h => CantorMass.reduce Z (cost_at Z (small X h) pe) je (fun _ e => e)) cover⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
