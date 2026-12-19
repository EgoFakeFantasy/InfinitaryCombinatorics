import MorassOrdinalChart

/-! # Locating the critical point and earlier labels

The chart fixes the old ordinals below its index whenever the
label reaches them. If it reaches κ, its value at the index is κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate LabelRow_d / labelRow_m (θ κ U B E G β i u F) in M :=
  ⟪∃ X, TerminalHull_d(U,B,E,κ,G,β,i,X) ∧ β ∈ X ∧
    OrdinalChart_d(θ,κ,β,X,u,F) ∧
    (∀ x ∈ i, (Same_d(x,β) ∨ x ∈ β) → rd_entry0_sat_l(x,x,F)) ∧
    ((Same_d(κ,β) ∨ κ ∈ β) → rd_entry0_sat_l(i,κ,F))⟫

set_predicate OnHull_d / onHull_m (κ U B E i F p) in M :=
  ⟪∃ X V j, Hull_d(U,B,E,i,p,p,X) ∧ Transitions.iso_sat(X,V,j) ∧
    Formula.satisfies_isTransitive_iff(V) ∧ FixedBy_d(j,i) ∧ rd_entry0_sat_l(κ,i,j) ∧
    ∀ x y, rd_entry0_sat_l(x,y,F) → rd_entry0_sat_l(y,x,j)⟫

theoremₛ label_row_on_hull (base : Base Z ω κ) (o : M.IsOrdinal θ) (bt : M.mem β θ)
    (arc : Archive Z ω U A)
    (d : LabelParameters_d κ G β p)
    (h : HullChart_d (pairs Z) ω κ A U L B E p i) :
    ∃ u F, LabelRow_d θ κ U B E G β i u F ∧ OnHull_d κ U B E i F p := by
  obtain ⟨X,g,_,_,V,_,_,_,_,_,_,_,j,v,sm,_,iso,_,fix,kj,_⟩ := h
  have bx := g.2.1.2.1 β ((d β).mpr (.inr (.inr rfl)))
  have kx := g.2.1.2.1 κ ((d κ).mpr (.inl rfl))
  obtain ⟨u,F,c,inv⟩ := ordinal_chart base o bt bx iso (arc.good v).tr sm
  have atPos {x t} (tx : Rd_entry_d t x j) (m : M.mem t X)
      (l : t = β ∨ M.mem t β) : Rd_entry_d x t F := by
    obtain ⟨y,a⟩ := (c.2.2 t).mpr ⟨m,l⟩
    exact Transitions.value_unique iso.function (inv _ _ a) tx ▸ a
  exact ⟨u,F,⟨X,⟨p,d,g⟩,bx,c,fun x xi => atPos (fix _ xi) (g.2.1.1 _ xi),atPos kj kx⟩,
    X,V,j,g,iso,(arc.good v).tr,fix,kj,inv⟩

theoremₛ label_row (base : Base Z ω κ) (o : M.IsOrdinal θ) (bt : M.mem β θ)
    (arc : Archive Z ω U A)
    (d : LabelParameters_d κ G β p)
    (h : HullChart_d (pairs Z) ω κ A U L B E p i) :
    ∃ u F, LabelRow_d θ κ U B E G β i u F := by
  obtain ⟨u,F,r,_⟩ := label_row_on_hull base o bt arc d h
  exact ⟨u,F,r⟩

theoremₛ LabelRow_d.last (r : LabelRow_d θ κ U B E G β i u F) :
    ∃ x, Rd_entry_d x β F := by
  obtain ⟨_,_,m,c,_⟩ := r
  exact (c.2.2 _).mpr ⟨m,.inl rfl⟩

theoremₛ LabelRow_d.includes (r : LabelRow_d θ κ U B E G α i u F)
    (s : LabelRow_d θ κ U B E G β l v H) (o : M.IsOrdinal θ)
    (bt : M.mem β θ) (il : M.MemberSubset i l)
    (m : Rd_entry_d y α H) (e : Rd_entry_d x t F) :
    ∃ z, Rd_entry_d z t H := by
  obtain ⟨X,a,_,c,_⟩ := r
  obtain ⟨Y,b,_,d,_⟩ := s
  obtain ⟨ay,ab⟩ := (d.2.2 α).mp ⟨_,m⟩
  obtain ⟨tx,l⟩ := (c.2.2 t).mp ⟨_,e⟩
  refine (d.2.2 _).mpr ⟨a.nested b il ay _ tx,?_⟩
  rcases l with rfl|ta
  · exact ab
  exact .inr (or_sub (o.mem bt) ab _ ta)

end InfinitaryCombinatorics.Jensen.Morass
