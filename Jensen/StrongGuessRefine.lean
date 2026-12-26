import StrongGuessMoved

/-! # Simultaneous refinement of an internal square

A single table of trials suffices, provided it has the same value
at every old accumulation point. All intermediate tables and
the resulting square are internal sets.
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


theoremₛ mark_table (rows : Rows Z κ θ S F) (p : Stable S F H) :
    ∃ J, Marks S F J ∧
      ∀ z C P A, Rd_entry_d z C F → Rd_entry_d z P H → Rd_entry_d z A J → Mark_d P C A := by
  let I := pairs Z
  obtainₛ U, pow := ⟪𝒫(θ)⟫
  obtainₛ (point) J, fn, read := ⟪z ∈ S ↦ A ∈ U |
    ∃ C P, rd_entry0_sat_l(z,C,F) ∧ rd_entry0_sat_l(z,P,H) ∧ Mark_d(P,C,A)⟫ using I
  case value =>
    intro z zs
    obtain ⟨C,f⟩ := rows.get z zs
    obtain ⟨P,e⟩ := p.get z zs
    obtain ⟨A,h⟩ := mark_exists Z P C
    have b : M.MemberSubset A θ := fun _ m =>
      rows.height.transitive _ (rows.bound f) _ ((rows.club f).1.1 _ ((h _).mp m).1)
    refine ⟨A,(pow _).mpr b,⟨C,P,f,e,h⟩,?_⟩
    rintro B ⟨C',P',g,t,k⟩
    obtain rfl := rows.unique f g
    obtain rfl := p.unique e t
    exact h.unique Z k
  have get (z C P A) (f : Rd_entry_d z C F) (e : Rd_entry_d z P H)
      (g : Rd_entry_d z A J) : Mark_d P C A := by
    obtain ⟨_,_,u,v,k⟩ := ((read _ _).mp g).2
    obtain rfl := rows.unique f u
    obtain rfl := p.unique e v
    exact k
  refine ⟨J,⟨table_of_function Z fn,?_,?_⟩,get⟩
  · intro z C A f g
    obtain ⟨P,e⟩ := p.get _ (rows.key f)
    exact fun x m => ((get _ _ _ _ f e g x).mp m).1
  intro z C y A B f m a g k
  obtain ⟨P,e⟩ := p.get _ (rows.key f)
  have ys := rows.below f m a
  obtain ⟨D,d⟩ := rows.get _ ys
  obtain ⟨Q,q⟩ := p.get _ ys
  obtain rfl := p.same f m a e q
  exact (get _ _ _ _ f e g).trace Z (get _ _ _ _ d q k) (rows.ord f) (rows.club f).1.1 m a
    (rows.trace f m a d)

theoremₛ move_table (rows : Rows Z κ θ S F) (p : Stable S F H)
    (marks : Marks S F J) (cut : TrimGraph S F J G) (kept : Rows Z κ θ S G) :
    ∃ R, Rows Z κ θ S R ∧ ∀ z C P D V, Rd_entry_d z C F → Rd_entry_d z P H →
      Rd_entry_d z D G → Rd_entry_d z V R → Moved_d (pairs Z) P z C D V := by
  let I := pairs Z
  obtainₛ U, pow := ⟪𝒫(θ)⟫
  obtainₛ (point) R, fn, read := ⟪z ∈ S ↦ V ∈ U |
    ∃ C P D, rd_entry0_sat_l(z,C,F) ∧ rd_entry0_sat_l(z,P,H) ∧
      rd_entry0_sat_l(z,D,G) ∧ Moved_d(P,z,C,D,V)⟫ using I
  case value =>
    intro z zs
    obtain ⟨C,f⟩ := rows.get z zs
    obtain ⟨P,e⟩ := p.get z zs
    obtain ⟨D,g⟩ := kept.get z zs
    obtain ⟨V,h⟩ := moved_exists Z P (rows.ord f) (rows.club f).1.1 (kept.club g).1.1
    have b : M.MemberSubset V θ := fun _ m =>
      rows.height.transitive _ (rows.bound f) _ (h.bound Z _ m)
    refine ⟨V,(pow _).mpr b,⟨C,P,D,f,e,g,h⟩,?_⟩
    rintro W ⟨C',P',D',b,c,d,k⟩
    obtain rfl := rows.unique f b
    obtain rfl := p.unique e c
    obtain rfl := kept.unique g d
    exact h.unique Z k (rows.ord f) (rows.club f).1.1 (kept.club g).1.1
  have get (z C P D V) (f : Rd_entry_d z C F) (e : Rd_entry_d z P H)
      (g : Rd_entry_d z D G) (v : Rd_entry_d z V R) : Moved_d (pairs Z) P z C D V := by
    obtain ⟨_,_,_,a,b,c,k⟩ := ((read _ _).mp v).2
    obtain rfl := rows.unique f a
    obtain rfl := p.unique e b
    obtain rfl := kept.unique g c
    exact k
  have sub {z C D} (f : Rd_entry_d z C F) (g : Rd_entry_d z D G) : M.MemberSubset D C := by
    obtain ⟨_,k⟩ := marks.get _ (rows.key f)
    exact (cut.read f k g).sub
  refine ⟨R,⟨table_of_function Z fn,rows.height,rows.index,rows.limits,fn.1,?_,?_,?_⟩,get⟩
  · intro z V u
    obtain ⟨_,_,_,f,_,g,h⟩ := ((read _ _).mp u).2
    obtain ⟨_,s⟩ := h.shift Z (rows.ord f) (rows.club f).1.1 (kept.club g) (sub f g)
    exact s.new_club
  · intro z V u
    obtain ⟨_,_,_,f,_,g,h⟩ := ((read _ _).mp u).2
    obtain ⟨_,s⟩ := h.shift Z (rows.ord f) (rows.club f).1.1 (kept.club g) (sub f g)
    exact s.short rows.index (kept.short g)
  intro z V y W u m a v
  obtain ⟨_,_,_,f,e,g,h⟩ := ((read _ _).mp u).2
  obtain ⟨_,_,_,d,q,b,k⟩ := ((read _ _).mp v).2
  obtain ⟨_,s⟩ := h.shift Z (rows.ord f) (rows.club f).1.1 (kept.club g) (sub f g)
  have prev := s.old_acc (rows.ord d) a
  have old := acc_mono (sub f g) prev
  obtain rfl := p.same f m old e q
  exact h.trace Z k (rows.ord f) (rows.club f).1.1 (kept.club g) (sub f g) m old
    (rows.club d).1.1 (kept.club b) (sub d b) (rows.trace f m old d) (kept.trace g m prev b)

end InfinitaryCombinatorics.Jensen.StrongGuessing
