import Formalizations.CHBracket.TrimFamily

/-!
# A uniform two-colour condition in the synchronized product

The new labels are the input addresses of the selected embedding.
They range over the whole interleaved space. The same two colours
work at every ground parameter and on every matching rectangle.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

open Plan Family

variable {M} {C : Type}

def Palette (p : M.Star) (K : Coordinates M.Later) (b : M.SquareB) :=
  ∀ z : M.Square ⊤, ∀ l : z.left ≤ p, ∀ k : z.right ≤ p,
    (∀ x y t, Match (K.view (liftAddr l x y)) (K.view (liftAddr k x t))) → cone z ≤ b

namespace Record
variable {V : C → M.SquareB} (d : M.Record V) (K : Coordinates M.Later)

theorem apply_at [Nonempty C] (inc : ∀ n, ↑(d.guard n) ⊆ K.support)
    (z : M.Square ⊤) (l : z.left ≤ d.root) (k : z.right ≤ d.root) (x y t)
    (ne : (K.view (liftAddr l x y)).1 ≠ (K.view (liftAddr k x t)).1) :
    ∃ r ≤ z, cone r ≤ V (d.color K (pull (base_mono l) x)
      (K.view (liftAddr l x y)) (K.view (liftAddr k x t))) := by
  obtain ⟨n,ok⟩ := d.uses K inc (pull (base_mono l) x) _ _ ne
  obtain ⟨r,sub,h⟩ := refine_duo l k x y t (pattern_fits (d.base n) n _)
    (pattern_fits (d.guard n) n _) (pattern_fits (d.guard n) n _)
  exact ⟨r,sub,(cone_mono h).trans ok⟩

theorem refine_color [Nonempty C] [Finite C] (inc : ∀ n, ↑(d.guard n) ⊆ K.support)
    (sort : K.Sorted) :
    ∃ p ≤ d.root, ∃ a : C × C, Palette p K (V a.1 ⊔ V a.2) := by
  obtain ⟨q,l,J,a,co,emb,lip,good⟩ :=
    Codec.parametric K.fair (d.joint K) d.root.base
  obtain ⟨p,h,e,change⟩ := trim_view (d.root.rebase l) K sort co emb lip
  have hp := h.trans (rebase_le l)
  have out (x y) : K.view (liftAddr hp x y) = J x (K.view y) := by
    rw [lift_comp h (rebase_le l),lift_rebase,change]
  have old (x) : pull (base_mono hp) x = pull l x := pull_eq e _ _ x
  refine ⟨p,hp,a,fun z lz kz matchAll => cone_le_of_dense fun w u => ?_⟩
  have left := Sync.left_le u
  have right := Sync.right_le u
  have lp := left.trans lz
  have kp := right.trans kz
  let x : A (Stage κ) := default
  let y : A M.Later := default
  let g := pull (base_mono lp) x
  let r := K.view (liftAddr lp x y)
  let s := K.view (liftAddr kp x y)
  have same : pull (base_mono lp) x = pull (base_mono kp) x :=
    pull_eq w.same _ _ x
  have m : Match r s := by
    unfold r s
    rw [lift_comp left lz,lift_comp right kz,
      pull_eq w.same (base_mono left) ((base_mono right).trans_eq z.same.symm) x,
      pull_target z.same.symm (base_mono right) ((base_mono right).trans_eq z.same.symm) x]
    exact matchAll _ _ _
  have hl : K.view (liftAddr (lp.trans hp) x y) = J g r := by
    rw [lift_comp lp hp,out]
  have hk : K.view (liftAddr (kp.trans hp) x y) = J g s := by
    rw [lift_comp kp hp,out,← same]
  have ne : (K.view (liftAddr (lp.trans hp) x y)).1 ≠ (K.view (liftAddr (kp.trans hp) x y)).1 := by
    rw [hl,hk]
    obtain ⟨n,_,v,_⟩ := m
    exact fun eq => v (congrFun (((emb _).first _ _).mp eq) n)
  obtain ⟨b,sub,dec⟩ := d.apply_at K inc w _ _ x y y ne
  rw [hl,hk,pull_comp (base_mono lp) (base_mono hp),old] at dec
  refine ⟨b,sub,dec.trans ?_⟩
  change V (d.color K (pull l g) (J g r) (J g s)) ≤ _
  rcases good g r s m with eq|eq
  · rw [eq]; exact le_sup_left
  rw [eq]; exact le_sup_right

end Record

variable (M)
theorem palette [Nonempty C] [Finite C] (V : C → M.SquareB) (tot : (⨆ i, V i) = ⊤)
    (r : M.Star) : ∃ p ≤ r, ∃ K : Coordinates M.Later, ∃ d : C × C,
      Palette p K (V d.1 ⊔ V d.2) := by
  obtain ⟨d,l⟩ := M.record V tot r
  obtain ⟨W,small,ne,omitBot,inc⟩ := d.coords
  obtain ⟨K,sort,e⟩ := (Coordinates.make W small ne omitBot).sort
  obtain ⟨p,k,a,t⟩ := d.refine_color K (fun n => by rw [e]; exact inc n) sort
  exact ⟨p,k.trans l,K,a,t⟩

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
