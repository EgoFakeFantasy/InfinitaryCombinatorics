import MatrixMatches
import RectangleCapture

/-! Strong eventual-difference unboundedness from a vertical family of coordinate readings. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate BaireRows_d / baireRows_m (w γ f) in M using I :=
  ⟪(∃ X, Formula.satisfies_isFunctionFromTo_iff(f,γ,X)) ∧
    ∀ i g, entry_sat_l(i,g,f) → Formula.satisfies_isFunctionFromTo_iff(g,w,w)⟫

set_predicate StrongMatches_d / strongMatches_m (w γ f μ) in M using I :=
  ⟪∀ Y, Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) →
    (∀ y ∈ Y, Formula.satisfies_isFunctionFromTo_iff(y,w,w)) →
    ∃ E, E ⊆ γ ∧ Formula.satisfies_cardinalLessOrEqual_iff(E,μ) ∧
      ∀ i ∈ γ, ¬ i ∈ E → ∀ g, entry_sat_l(i,g,f) → ∀ y ∈ Y, Stem.matches_sat_l(w,g,y)⟫
end

variable (box : Box pairs w b δ γ W X L F' G' D V P Q A T t)
include box
variable (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))

/-- The same function works simultaneously for every infinite
ground cardinal. A new family of size ≤ μ costs at most μ
exceptional indices, whether or not μ is regular. -/
theoremₛ strong_matches (nat : (large).IsOmega (e w)) (book : Free_d M w P Q E) :
    ∃ f, BaireRows_d (op) (e w) (e γ) f ∧ ∀ μ, M.IsInfiniteCardinal pairs w μ →
      StrongMatches_d (op) (e w) (e γ) f (e μ) := by
  obtain_dep ⟨H,sub,reflect⟩ := simultaneous Z box gen e chk full inj C₀
  obtain_dep ⟨X',f,fn,read⟩ := readings C₀ nat (e γ) (e E) H
  refine ⟨f,⟨⟨X',fn⟩,fun i g ig => (read i g ig).1⟩,?_⟩
  intro μ inf Y bound family
  obtainₛ N,square := ⟪w × w⟫ using pairs
  have id' : card w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨u,hu⟩ := ZF.countable_product_l pairs zf box.omega id' id' square
  obtain_dep ⟨v,hv⟩ := inf.2
  have size : card N μ := ZF.exists_compositionInjection zf pairs hu hv
  have graphs (y) (hy : y ∈ Y) : (large).MemberSubset y (e N) := by
    intro a ha
    have fy := family _ hy
    obtain_dep ⟨n,m,key⟩ := fy.1.1 _ ha
    have nm : Entry_d (large) n m y := ⟨a,key,ha⟩
    exact (image_product_l e inj full square a).mpr
      ⟨n,fy.input_mem_of_pairMember nm,m,fy.output_mem_of_pairMember nm,key⟩
  obtain_dep ⟨S,F,G,B,R,I,_,_,_,⟨r,ir⟩,law,ι,inc,⟨Y',rfl⟩,j,align,ij,fj,others⟩ :=
    reflect μ N inf size Y bound graphs
  refine ⟨e I,?_,⟨e r,image_injection_l e inj full ir⟩,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := (full I a).mp ha
    exact (full γ _).mpr ⟨i,((law i).mp hi).1,rfl⟩
  intro a ha out g ag
  obtain ⟨i,hi,rfl⟩ := (full γ a).mp ha
  have off : ¬ M.mem i I := fun h => out ((full _ _).mpr ⟨i,h,rfl⟩)
  have h := image_free Z inc.zfc j ij fj book
  have sub' y (key : Entry_d (large) (e i) y H) : y ∈ ι (j P) := by
    rw [align]
    exact (sub _ _ key).2
  have guess : Tune_d (op) (ι (j w)) (ι (j E)) H (e i) g := by
    rw [align,align]
    exact read _ _ ag
  rw [← align w] at family ⊢
  exact matches_family inc.zfc C₀ ι inc.injective inc.full h sub' (others i hi off) guess family

end Matrix
end InfinitaryCombinatorics.CountableSupport
