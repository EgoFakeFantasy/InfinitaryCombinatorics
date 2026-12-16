import InfinitaryCombinatorics.PCF.MenuCarrier

/-!
# Anchor the entire block in the new sum after selecting all the cuts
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

structure MenuAtlas (k : Point δ → Cardinal.{u}) (i : Point δ)
    (g : ℕ → Point δ → Ordinal.{u})
    (F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))) : Prop where
  matrix : FloorMatrix (k i) (menuData k g) F (fun m => menuRaw (m+1) i)
  size : ∀ y, #(Point δ) < menuData k g y

theorem CutRowData.menu_atlas (p : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (g : ℕ → Point δ → Ordinal.{u}) : ∃ F, MenuAtlas k i g F := by
  have hh : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hh]
    exact (mul_le_mul' le_rfl p.uncountable.le).trans_eq (mul_eq_self p.uncountable.le)
  have he : #((Point δ × ℕ) ⊕ (Point δ × ℕ)) ≤ δ := by
    simp only [mk_sum,lift_id]
    exact (add_le_add hp hp).trans_eq (add_eq_self p.uncountable.le)
  have hg (y) := he.trans_lt (p.menu_regular g y).2
  obtain ⟨F,hF⟩ := jech_9_5 (fun y => (p.menu_regular g y).1) hg
  have hs := p.continuous.singular p.strict hi p.uncountable (p.large i)
  exact ⟨F,⟨hs,p.vertical i,fun y => (p.menu_regular g y).1,hg,hF,fun _ => rfl⟩,
    fun y => hh.trans_lt (p.menu_regular g y).2⟩

end InfinitaryCombinatorics.PCF
