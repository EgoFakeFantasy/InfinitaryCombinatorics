import ScheduleAbsolute

/-! # Equality and least representatives on the next level

Two subsets of U named with visible parameters may agree on X
without being equal. Phase six supplies a visible disagreement
whenever they differ. Consequently the comparison of names descends
to their values, and a visible least representative remains least. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

namespace Chart
variable (h : Chart Z ω U L X V N j)
include h

theoremₛ lex (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j) :
    Lex_d L i x y k a b ↔ Lex_d N i' x' y' k' a' b' :=
  or_congr (h.rel _ _ _ _ e l) (and_congr (h.eq e l) (or_congr (h.rel _ _ _ _ f p)
    (and_congr (h.eq f p) (h.rel _ _ _ _ g q))))

theoremₛ draw_mem (u : Access Z U L X D₀) (lt : 5 < D₀)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (r : Rd_entry_d z z' j) (d : Draw_d U i x y w) (b : Draw_d V i' x' y' w') :
    M.mem z w ↔ M.mem z' w' := by
  rw [d z,b z']
  exact and_congr ⟨fun _ => h.tar r,fun _ => h.sub _ (h.src r)⟩ (h.query u lt e f g r)

theoremₛ draw_eq (u : Access Z U L X D₀) (lt : 6 < D₀)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j)
    (d : Draw_d U i x y w) (r : Draw_d U k a b v)
    (d' : Draw_d V i' x' y' w') (r' : Draw_d V k' a' b' v') :
    w = v ↔ w' = v' := by
  have t : 5 < D₀ := by omega
  constructor
  · rintro rfl
    apply Z.1.eq_of_same_members
    intro z'
    classical
    by_cases zv : M.mem z' V
    · obtain ⟨z,c⟩ := h.back zv
      exact (h.draw_mem u t e f g c d d').symm.trans (h.draw_mem u t l p q c r r')
    exact ⟨fun a => (zv (d'.sub _ a)).elim,fun a => (zv (r'.sub _ a)).elim⟩
  rintro rfl
  apply Z.1.eq_of_same_members
  intro z
  rw [d z,r z]
  apply and_congr_right
  intro zu
  apply Classical.byContradiction
  intro n
  obtain ⟨a₀,s,m⟩ := u.disagree lt (h.src e) (h.src f) (h.src g) (h.src l)
    (h.src p) (h.src q) zu n
  obtain ⟨a₁,c⟩ := h.map s
  apply m
  have ab : Query_d i' x' y' a₁ ↔ Query_d k' a' b' a₁ :=
    ⟨fun a => ((r' _).mp ((d' _).mpr ⟨h.tar c,a⟩)).2,
      fun a => ((d' _).mp ((r' _).mpr ⟨h.tar c,a⟩)).2⟩
  exact (h.query u t e f g c).trans (ab.trans (h.query u t l p q c).symm)

theoremₛ low (u : Access Z U L X D₀) (lt : 6 < D₀)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (d : Low_d U L w i x y) (d' : Draw_d V i' x' y' w') : Low_d V N w' i' x' y' := by
  refine ⟨⟨h.tar e,h.tar f,h.tar g,d'⟩,?_⟩
  rintro k' a' b' ⟨kv,av,bv,r'⟩ c
  obtain ⟨k,l⟩ := h.back kv
  obtain ⟨a,p⟩ := h.back av
  obtain ⟨b,q⟩ := h.back bv
  obtain ⟨v,r⟩ := draw_ex Z U k a b
  have eq := (h.draw_eq u lt e f g l p q d.1.2.2.2 r d' r').mpr rfl
  subst v
  exact d.2 k a b ⟨h.sub _ (h.src l),h.sub _ (h.src p),h.sub _ (h.src q),r⟩
    ((h.lex l p q e f g).mpr c)

theoremₛ normal (u : Access Z U L X D₀) (lt : 6 < D₀)
    (e : Rd_entry_d i i' j) (f : Rd_entry_d x x' j) (g : Rd_entry_d y y' j)
    (l : Rd_entry_d k k' j) (p : Rd_entry_d a a' j) (q : Rd_entry_d b b' j)
    (d : Normal_d U L i x y k a b) : Normal_d V N i' x' y' k' a' b' := by
  obtain ⟨w,r,t⟩ := d
  obtain ⟨w',r'⟩ := draw_ex Z V i' x' y'
  obtain ⟨v',t'⟩ := draw_ex Z V k' a' b'
  obtain rfl := (h.draw_eq u lt e f g l p q r t.1.2.2.2 r' t').mp rfl
  exact ⟨_,r',h.low u lt l p q t t'⟩

end Chart


end InfinitaryCombinatorics.Jensen.Fine
