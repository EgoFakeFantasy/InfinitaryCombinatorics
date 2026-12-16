import InfinitaryCombinatorics.PCF.OrderedCutSpine

/-!
# All mixed-cut data above an arbitrary original section
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}

structure OrderedCutAssembly (k : Point δ → Cardinal.{u}) (S : Set (Point δ))
    (i : Point δ) (R : ℕ) (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (Z : Point δ → ℕ → Point δ → Ordinal.{u}) (H : Point δ → Point δ → ℕ)
    (q : Point δ → Point δ) {D : Point δ → Cardinal.{u}} {n : ℕ}
    (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1)))
    (F : Section (fun l => finStep (k l) (n+1))) : Prop where
  data : LowCutAssembly k S i R e x (fun j r l => (Z j r l).cof) H q
  ordered : ∀ j ∈ range e, OrderedCutLayer k S j R (x j) (Z j) (H j) (s j) F

theorem OrderedCutSpine.arrange (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : ∀ j, Point (B j (n+1)) → Section (fun l => finStep (k l) (a+n+1))}
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (F : Section (fun l => finStep (k l) (a+n+1))) :
    ∃ Z H, OrderedCutAssembly k S i R e x Z H q (D := fun j => B j (n+1)) s F := by
  have hl (j) (hj : j ∈ range e) :
      ∃ d H, OrderedCutLayer k S j R (x j) d H (s j) F := by
    obtain ⟨t,b,p⟩ := w.layers j hj
    exact p.ordered_layer h n (hs j hj) F
  choose! Z H hd using hl
  exact ⟨Z,H,⟨w.outer,w.cofinal,fun j hj => (hd j hj).data,w.addr,w.cells⟩,hd⟩

end InfinitaryCombinatorics.PCF
