import InfinitaryCombinatorics.PCF.MenuActual

/-!
# A single signed menu realizes all requested ranks on the original chosen leaves
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}
  {V : Set (Point δ)} {F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

structure WholeMenu (k : Point δ → Cardinal.{u}) (i : Point δ) (a : ℕ)
    (g : ℕ → Point δ → Ordinal.{u}) (r : ℕ → ℕ)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (Y Z : Set (Point δ)) (u : Point δ → ℕ) (V : Set (Point δ)) (t : Point δ → ℕ)
    (F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))) (N : ℕ) : Prop where
  atlas : MenuAtlas k i g F
  cover : CoversFloor (k i) F N
  budget : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N)
  signed : FloorMenu (k i) (menuData k g) F r (menuPacket V q t)
  below : ∀ l ∈ Y, k l < k i

theorem SharedCutWitness.menu_realize
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (p₀ : MenuAtlas k i g F) (h₀ : CutRowData k μ G C)
    (vp : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) r g)
    (hv : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N))
    (hn : CoversFloor (k i) F N) :
    WholeMenu k i a g r e x q Y Z u V t F N := by
  refine ⟨p₀,hn,hv,⟨?_,w.menu_column p₀ h₀ vp hv⟩,fun _ hl => h₀.strict (w.below _ hl)⟩
  rintro m _ ⟨l,hl,rfl⟩
  exact (MenuEvent.actual hv hl).2.2.2.1

end InfinitaryCombinatorics.PCF
