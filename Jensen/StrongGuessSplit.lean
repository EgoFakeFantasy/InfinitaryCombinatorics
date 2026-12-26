import StrongGuessReservoir

/-! # Turning reservoirs into a split square -/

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


theoremₛ intersection_marks (rows : Rows Z κ θ S F) (p : Stable S F K) :
    ∃ J, Marks S F J ∧ ∀ z C D A,
      Rd_entry_d z C F → Rd_entry_d z D K → Rd_entry_d z A J → Trace C D A := by
  let I := pairs Z
  obtainₛ U, pow := ⟪𝒫(θ)⟫
  obtainₛ (point) J, fn, read := ⟪z ∈ S ↦ A ∈ U | ∃ C D,
    rd_entry0_sat_l(z,C,F) ∧ rd_entry0_sat_l(z,D,K) ∧ (∀ x, x ∈ A ↔ x ∈ C ∧ x ∈ D)⟫ using I
  case value =>
    intro z m
    obtain ⟨C,f⟩ := rows.get _ m
    obtain ⟨D,d⟩ := p.get _ m
    obtainₛ A, a := ⟪x ∈ C | x ∈ D⟫
    have s : M.MemberSubset A θ := fun x k =>
      rows.height.transitive _ (rows.bound f) _ ((rows.club f).1.1 _ ((a x).mp k).1)
    refine ⟨A,(pow _).mpr s,⟨C,D,f,d,a⟩,?_⟩
    rintro B ⟨V,W,g,h,t⟩
    obtain rfl := rows.unique f g
    obtain rfl := p.unique d h
    exact Z.1.eq_of_same_members _ _ fun x => (a x).trans (t x).symm
  have val (z C D A) (f : Rd_entry_d z C F) (d : Rd_entry_d z D K) (e : Rd_entry_d z A J) :
      Trace C D A := by
    obtain ⟨V,W,g,h,t⟩ := ((read z A).mp e).2
    obtain rfl := rows.unique f g
    obtain rfl := p.unique d h
    exact t
  have tbl := table_of_function Z fn
  refine ⟨J,⟨tbl,?_,?_⟩,val⟩
  · intro z C A f e
    obtain ⟨_,d⟩ := p.get _ (rows.key f)
    exact fun x m => ((val _ _ _ _ f d e x).mp m).1
  intro z C y A B f m a e g
  obtain ⟨_,d⟩ := p.get _ (rows.key f)
  obtain ⟨_,k⟩ := p.get _ (tbl.key g)
  obtain rfl := p.same f m a d k
  obtain ⟨V,v⟩ := rows.get y (tbl.key g)
  intro x
  exact (val _ _ _ _ v k g x).trans
    ⟨fun ⟨xv,xd⟩ => ⟨(val _ _ _ _ f d e x).mpr ⟨((rows.trace f m a v x).mp xv).1,xd⟩,
      ((rows.trace f m a v x).mp xv).2⟩,fun ⟨xa,xy⟩ =>
      ⟨(rows.trace f m a v x).mpr ⟨((val _ _ _ _ f d e x).mp xa).1,xy⟩,
        ((val _ _ _ _ f d e x).mp xa).2⟩⟩

theoremₛ trim_intersection (Z : M.Models ZF) (o : M.IsOrdinal θ) (m : M.mem z θ)
    (c : Oc_club_d z C) (d : Oc_club_d θ D) (t : Trace C D A)
    (a : Oc_acc_d A z) (h : Trim_d z C A V) : V = A := by
  apply Z.1.eq_of_same_members
  intro x
  refine ⟨?_,h.include_marks (fun _ k => ((t _).mp k).1) a x⟩
  intro k
  rcases h.closed_case a k with e|e
  · exact e
  have xc := h.sub _ k
  exact (t _).mpr ⟨xc,d.1.2 x (o.transitive _ m _ (c.1.1 _ xc))
    (acc_mono (fun _ p => ((t _).mp p).2) e)⟩

theoremₛ split_of_reservoirs (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (p : Stable S F H) (labels : ∀ {z i}, Rd_entry_d z i H → M.mem i κ)
    (ready : ∀ δ, M.mem δ κ → ∃ i, M.mem i κ ∧ M.MemberSubset δ i ∧
      Reservoir_d (pairs Z) κ θ F H i) :
    ∃ G, Split Z κ θ S G H := by
  obtain ⟨_,_,fn,cap⟩ := choose_clubs ctx rows H
  obtain ⟨K,k,read⟩ := stable_composition Z p labels fn
  obtain ⟨J,marks,get⟩ := intersection_marks rows k
  obtain ⟨G,trim,r⟩ := trim_graph rows marks
  refine ⟨G,r,trim.stable rows marks p,labels,?_⟩
  intro δ m
  obtain ⟨i,l,le,u⟩ := ready _ m
  obtain ⟨D,_,d⟩ := fn.2.2 i l
  refine ⟨i,l,le,?_⟩
  intro E e
  obtain ⟨z,C,A,h,f,t,inc,a,b⟩ := (cap _ _ d).2 u E e
  obtain ⟨B,g⟩ := marks.get _ (rows.key f)
  obtain ⟨V,v⟩ := r.get _ (rows.key f)
  have j := get _ _ _ _ f (read _ _ _ h d) g
  obtain rfl := Z.1.eq_of_same_members A B (fun x => (t x).trans (j x).symm)
  obtain rfl := trim_intersection Z rows.height (rows.bound f) (rows.club f)
    (cap _ _ d).1 t a (trim.read f g v)
  exact ⟨_,_,h,v,inc,b⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
