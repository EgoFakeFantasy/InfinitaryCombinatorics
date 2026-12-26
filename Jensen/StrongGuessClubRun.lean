import StrongGuessBase

/-! # Internal club intersections along an exclusion run

For arbitrary club tests on subsets of θ we construct one
club E. Every small C has a stage with C ∩ E ⊆ C ∩ D ⊆ test(D)
for the club D remaining at that stage. No recursion over the
ambient order on model ordinals is used.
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


open InfinitaryCombinatorics.Jensen.Morass (Few_d)

theoremₛ Run.inter (run : Run Z κ θ R F) (ctx : Context Z ω κ θ)
    (pow : M.IsPowerSetOf U θ) (g : M.IsSetFunctionFromTo (pairs Z) G U W)
    (clubs : ∀ A E, Rd_entry_d A E G → Oc_club_d θ E)
    (test : ∀ i A E, M.mem i κ → Rd_entry_d A E G → ∀ x,
      Keep_d R i A x ↔ M.mem x θ ∧ M.mem x E)
    (sub : M.MemberSubset δ κ) (m : M.mem δ θ) :
    ∃ D, Oc_club_d θ D ∧ ∀ x, M.mem x D ↔ M.mem x θ ∧
      ∀ j B, M.mem j δ → Rd_entry_d j B F → Keep_d R j B x := by
  let I := pairs Z
  obtainₛ (point) H, f, read := ⟪j ∈ δ ↦ E ∈ W | ∃ A,
    rd_entry0_sat_l(j,A,F) ∧ rd_entry0_sat_l(A,E,G)⟫ using I
  case value =>
    intro j k
    obtain ⟨A,e⟩ := run.get _ (sub _ k)
    obtain ⟨E,n,a⟩ := g.2.2 _ ((pow _).mpr (run.sub e))
    refine ⟨E,n,⟨A,e,a⟩,?_⟩
    rintro D ⟨B,h,l⟩
    obtain rfl := run.unique e h
    exact g.1.2 _ _ _ a l
  obtain ⟨D,d,h⟩ := ctx.inter m f (fun j E e => by
    obtain ⟨_,_,a⟩ := ((read j E).mp e).2
    exact clubs _ _ a)
  refine ⟨D,d,?_⟩
  intro x
  apply (h x).trans
  constructor
  · rintro ⟨xt,b⟩
    refine ⟨xt,?_⟩
    intro j B k e
    obtain ⟨E,_,a⟩ := g.2.2 _ ((pow _).mpr (run.sub e))
    exact (test _ _ _ (run.key e) a _).mpr ⟨xt,b _ _ ((read j E).mpr ⟨k,B,e,a⟩)⟩
  rintro ⟨xt,b⟩
  refine ⟨xt,?_⟩
  intro j E e
  obtain ⟨k,A,t,u⟩ := (read j E).mp e
  exact ((test _ _ _ (run.key t) u _).mp (b _ _ k t)).2

theoremₛ club_run (ctx : Context Z ω κ θ)
    (pow : M.IsPowerSetOf U θ) (g : M.IsSetFunctionFromTo (pairs Z) G U W)
    (clubs : ∀ A E, Rd_entry_d A E G → Oc_club_d θ E) :
    ∃ E, Oc_club_d θ E ∧ ∀ C, Few_d (pairs Z) κ C →
      ∃ D B, Oc_club_d θ D ∧ Rd_entry_d D B G ∧ M.MemberSubset E D ∧
        ∀ x, M.mem x C → M.mem x D → M.mem x B := by
  obtain ⟨R,test⟩ := club_tests Z κ θ g
  obtain ⟨F,run⟩ := run_exists Z ctx.choice ctx.kc.1 θ R
  obtain ⟨E,c,e⟩ := run.inter ctx pow g clubs test (fun _ m => m) ctx.kt
  refine ⟨E,c,?_⟩
  intro C small
  obtain ⟨i,D,f,stop⟩ := run.stable ctx.choice ctx.kc small
  have ik := run.key f
  obtain ⟨A,a,k⟩ := run.inter ctx pow g clubs test (ctx.kc.1.transitive _ ik)
    (ctx.ht.1.transitive _ ctx.kt _ ik)
  obtain rfl := Z.1.eq_of_same_members A D fun x => (k x).trans (run.read f x).symm
  obtain ⟨B,_,h⟩ := g.2.2 _ ((pow _).mpr (run.sub f))
  refine ⟨_,B,a,h,?_,fun x m l => ((test _ _ _ ik h x).mp (stop x m l)).2⟩
  intro x m
  obtain ⟨xt,b⟩ := (e _).mp m
  exact (k _).mpr ⟨xt,fun j P _ t => b _ _ (run.key t) t⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
