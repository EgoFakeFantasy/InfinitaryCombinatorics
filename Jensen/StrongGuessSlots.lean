import StrongGuessBase

/-! # Internal codes below endpoints

Choose injections y → κ for all y < θ by collection and choice.
A triple is eligible at capacity j when its last coordinate has
a slot below j at the right endpoint. Restricting to successive
points of one row makes the number of eligible triples small.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


open InfinitaryCombinatorics.Jensen.Morass (Few_d few_mem)

theoremₛ triple (Z : M.Models ZF) (x y w : M.Domain) : ∃ p, Rd_triple_d p x y w := by
  obtain ⟨q,h⟩ := (pairs Z).total y w
  obtain ⟨p,k⟩ := (pairs Z).total x q
  exact ⟨p,q,h,k⟩

def Box (X Y W U : M.Domain) : Prop :=
  ∀ a, M.mem a U ↔ ∃ x, M.mem x X ∧ ∃ y, M.mem y Y ∧ ∃ w, M.mem w W ∧ Rd_triple_d a x y w

theoremₛ box_of_products (b : M.IsCartesianProduct (pairs Z) B Y W)
    (u : M.IsCartesianProduct (pairs Z) U X B) : Box X Y W U := by
  intro a
  constructor
  · intro m
    obtain ⟨x,h,p,k,t⟩ := (u a).mp m
    obtain ⟨y,l,w,n,q⟩ := (b p).mp k
    exact ⟨x,h,y,l,w,n,p,q,t⟩
  rintro ⟨x,h,y,l,w,n,p,q,t⟩
  exact (u a).mpr ⟨x,h,p,(b p).mpr ⟨y,l,w,n,q⟩,t⟩

theoremₛ box_exists (Z : M.Models ZF) (X Y W : M.Domain) : ∃ U, Box X Y W U := by
  let I := pairs Z
  obtainₛ B, b := ⟪Y × W⟫ using I
  obtainₛ U, u := ⟪X × B⟫ using I
  exact ⟨U,box_of_products b u⟩

structure Slots (Z : M.Models ZF) (κ θ V : M.Domain) : Prop extends Table θ V where
  inj : ∀ {y f}, Rd_entry_d y f V → M.IsSetInjectionFromTo (pairs Z) f y κ

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Address_d / addressGuess_m (κ y f) in M using I :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(f,y,κ)⟫

theoremₛ Context.slots (ctx : Context Z ω κ θ) : ∃ V, Slots Z κ θ V := by
  let I := pairs Z
  let φ : BinarySchema 1 := {code := closedₛ addressGuess_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => κ,fun _ => κ⟩
  have read y f : φ.denote ρ y f ↔ Address_d I κ y f := readₛ addressGuess_sat_l I Z.1 ..
  obtain ⟨_,V,g,s⟩ := ZFC.collect_choice_l I ctx.choice φ ρ θ
    (fun _ m => (ctx.initial m).imp fun _ h => (read _ _).mpr h)
  exact ⟨V,table_of_function Z g,fun e => (read _ _).mp (s _ _ e)⟩

set_predicate Slot_d / slotGuess_m (V y w i) in M :=
  ⟪∃ f, rd_entry0_sat_l(y,f,V) ∧ rd_entry0_sat_l(w,i,f)⟫

set_predicate Pool_d / poolGuess_m (V j y w) in M :=
  ⟪∃ i ∈ j, Slot_d(V,y,w,i)⟫

set_predicate Key_d / keyGuess_m (V j C a) in M :=
  ⟪∃ x y w, rd_triple0_sat_l(a,x,y,w) ∧ Step_d(C,x,y) ∧ Pool_d(V,j,y,w)⟫

set_predicate Coordinate_d / coordinateGuess_m (V C a b) in M :=
  ⟪∃ x y w i, rd_triple0_sat_l(a,x,y,w) ∧ Step_d(C,x,y) ∧
    Slot_d(V,y,w,i) ∧ kpair0_sat_l(b,x,i)⟫

theoremₛ Slots.small (slots : Slots Z κ θ V) (ctx : Context Z ω κ θ)
    (sub : M.MemberSubset C θ) (m : M.mem j κ) (few : Few_d (pairs Z) κ C)
    (all : ∀ a, M.mem a A → Key_d V j C a) : Few_d (pairs Z) κ A := by
  let I := pairs Z
  obtainₛ B, prod := ⟪C × j⟫ using I
  apply (ctx.product few (few_mem Z m) prod).subsize
  obtainₛ (point) G, g, read := ⟪a ∈ A ↦ b ∈ B | Coordinate_d(V,C,a,b)⟫ using I
  case value =>
    intro a n
    obtain ⟨x,y,w,t,s,i,k,f,e,h⟩ := all _ n
    obtain ⟨b,p⟩ := I.total x i
    refine ⟨b,(prod _).mpr ⟨x,s.1,i,k,p⟩,⟨x,y,w,i,t,s,⟨f,e,h⟩,p⟩,?_⟩
    rintro d ⟨u,v,l,o,q,_,⟨r,rr,z⟩,a'⟩
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t q
    obtain rfl := slots.unique e rr
    obtain rfl := (slots.inj e).1.1.2 _ _ _ h z
    exact kpair_unique_l M Z.1 p a'
  refine ⟨G,g,?_⟩
  intro a b d h k
  obtain ⟨x,y,w,i,t,s,⟨f,e,v⟩,q⟩ := ((read a d).mp h).2
  obtain ⟨l,n,u,o,p,r,⟨g,b',c⟩,z⟩ := ((read b d).mp k).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M q z
  obtain rfl := s.unique Z ctx.ht.1 sub r
  obtain rfl := slots.unique e b'
  obtain rfl := (slots.inj e).2 _ _ _ v c
  exact pn_triple_unique_l Z.1 t p

end InfinitaryCombinatorics.Jensen.StrongGuessing
