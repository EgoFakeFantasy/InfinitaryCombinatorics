import MorassTwoChartAnswer

/-! # A single function on all compatible marked charts

The graph contains exactly the canonical answers. Its range
lies in the powerset of a fixed product. No smallness assumption
on the number of charts and no choice of an enumeration is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate MarkTable_d / morassTwoMarkTable_m (u w α m R) in M :=
  ⟪(∃ P Q, fn0_sat_l(P,Q,R) ∧ ∀ z, z ∈ P ↔ ChartKey_d(u,α,m,z)) ∧
    ∀ z g, rd_entry0_sat_l(z,g,R) ↔ ChartAnswer_d(u,w,α,m,z,g)⟫

theoremₛ Roomy_d.table (a : Roomy_d u w α m)
    (Z : M.Models ZF) (ou : M.IsOrdinal u) (ow : M.IsOrdinal w) :
    ∃ R, MarkTable_d u w α m R := by
  let I := pairs Z
  obtain ⟨P,req⟩ := chart_pool Z ou α m
  obtainₛ X, cart := ⟪α × w⟫ using I
  obtainₛ Q, pow := ⟪𝒫(X)⟫
  obtainₛ R, fn, read :=
    ⟪z ∈ P ↦ g ∈ Q | ChartAnswer_d(u,w,α,m,z,g)⟫ using I
  case total => exact fun _ p => ((req _).mp p).answer Z ou ow a
  case unique => exact fun _ _ _ _ p q => p.unique q Z ou ow a.1
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,_,r,p⟩
    apply (pow _).mpr
    intro b h
    obtain ⟨_,k,_,l,e⟩ := p.1.1.fn.1 _ h
    exact (cart _).mpr ⟨_,r.2.2.1 _ k,_,l,e⟩
  exact ⟨R,⟨P,Q,fn0_of_function_l (ZF.modelsKP Z) fn,req⟩,
    fun _ _ => (read _ _).trans ⟨And.right,fun p => ⟨(req _).mpr p.key,p⟩⟩⟩

theoremₛ MarkTable_d.get (p : MarkTable_d u w α m R)
    (c : TrackCode_d z σ β f t) (r : ReadyChart_d u α m σ β f t) :
    ∃ g, Rd_entry_d z g R ∧ PlacedMarks_d u β w α m f t g := by
  obtain ⟨_,_,fn,req⟩ := p.1
  obtain ⟨_,_,v⟩ := fn.2.1 z ((req _).mpr ⟨σ,β,f,t,c,r⟩)
  exact ⟨_,v,((p.2 _ _).mp v).read c⟩

theoremₛ MarkTable_d.shared (p : MarkTable_d u w α m R)
    (Z : M.Models ZF) (ow : M.IsOrdinal w)
    (c : TrackCode_d i σ β f t) (k : TrackCode_d j δ γ a b)
    (ig : Rd_entry_d i g R) (jh : Rd_entry_d j h R)
    (e : Rd_entry_d z y g) (d : Rd_entry_d z l h)
    (r : MarkCut_d u f t z x) (s : MarkCut_d u a b z x) : y = l :=
  (((p.2 _ _).mp ig).read c).common (((p.2 _ _).mp jh).read k) Z ow e d r s

end InfinitaryCombinatorics.Jensen.MorassTwo
