import InfinitaryCombinatorics.PCF.MenuGap

/-!
# A single new progressive sum of genuine profiles and all original labels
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

/- Padding is only on the profile side, and is proved inactive on
every index later placed into the menu of actual profiles. -/
noncomputable section

def menuData (k : Point δ → Cardinal.{u}) (g : ℕ → Point δ → Ordinal.{u}) :
    (Point δ × ℕ) ⊕ (Point δ × ℕ) → Cardinal.{u} :=
  Sum.elim (fun x => max (Order.succ δ) (endpointCofs (g x.2) x.1)) (rowArray k)

end

def menuLow (m : ℕ) (l : Point δ) : (Point δ × ℕ) ⊕ (Point δ × ℕ) :=
  Sum.inl (l,m)

def menuRaw (m : ℕ) (l : Point δ) : (Point δ × ℕ) ⊕ (Point δ × ℕ) :=
  Sum.inr (l,m)

theorem CutRowData.menu_regular (p : CutRowData k μ G C) (g : ℕ → Point δ → Ordinal.{u})
    (y) : (menuData k g y).IsRegular ∧ δ < menuData k g y := by
  rcases y with ⟨l,m⟩ | ⟨l,m⟩
  · change (max (Order.succ δ) (endpointCofs (g m) l)).IsRegular ∧
      δ < max (Order.succ δ) (endpointCofs (g m) l)
    refine ⟨?_,(Order.lt_succ δ).trans_le (le_max_left _ _)⟩
    rcases le_total (Order.succ δ) (endpointCofs (g m) l) with hh|hh
    · rw [max_eq_right hh]
      exact endpointCofs_regular _ _
    rw [max_eq_left hh]
    exact isRegular_succ p.uncountable.le
  refine ⟨rowArray_regular p.aleph (l,m),?_⟩
  change δ < horizontalRow k m l
  cases m with
  | zero => exact (p.large _).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  | succ n => exact (p.large _).trans (lt_finStep_succ _ _)

end InfinitaryCombinatorics.PCF
