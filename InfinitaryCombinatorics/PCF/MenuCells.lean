import InfinitaryCombinatorics.PCF.MenuOriginal

/-!
# Budgeted simultaneous tests on both sides of the same presentation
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

def MenuEvent (k : Point δ → Cardinal.{u}) (i : Point δ) (a : ℕ)
    (g : ℕ → Point δ → Ordinal.{u}) (r : ℕ → ℕ) (Z : Set (Point δ)) (q : Point δ → Point δ)
    (u : Point δ → ℕ) (F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ)))
    (N s : ℕ) (l : Point δ) : Prop :=
  l ∈ Z ∧ s ≤ u (q l) ∧ ∀ m ≤ s,
    (menuData k g (menuLow m l) = (g m l).cof ∧ δ < (g m l).cof ∧ (g m l).cof < k l) ∧
    FloorPass (k i) F (r m) (menuLow m l) ∧
    menuRaw (menuSlot a m) l ∉ MenuHats (k i) F N

theorem FloorProfiles.event_menu (v : FloorProfiles k i J r g)
    (p : MenuAtlas k i g F) (hi : δ < k i) (hh : FullRowsOn k J i a τ)
    (hz : J.Eventually Z) (hu : HeightDiverges (J.pushforward q) u) (N s : ℕ) :
    J.Eventually (MenuEvent k i a g r Z q u F N s) := by
  have hs : J.Eventually fun l => s ≤ u (q l) :=
    (J.pushforward q).eventually_mono (hu s) fun _ h' => h'.le
  refine J.eventually_and hz (J.eventually_and hs (owner_eventually_below ?_ s))
  exact fun m => J.eventually_and (v.unpadded hi m) (J.eventually_and
    (v.signed p hi m) (hh.avoid_menu p v.proper N m))

def menuSites (V : Set (Point δ)) (q : Point δ → Point δ) (t : Point δ → ℕ)
    (m : ℕ) : Set (Point δ) := {l ∈ V | 0 < t (q l) ∧ m ≤ t (q l)}

def menuPacket (V : Set (Point δ)) (q : Point δ → Point δ) (t : Point δ → ℕ)
    (m : ℕ) : Set ((Point δ × ℕ) ⊕ (Point δ × ℕ)) :=
  menuLow m '' menuSites V q t m

def menuOriginals (V : Set (Point δ)) (q : Point δ → Point δ) (t : Point δ → ℕ)
    (a : ℕ) : Set ((Point δ × ℕ) ⊕ (Point δ × ℕ)) :=
  ⋃ m, menuRaw (menuSlot a m) '' menuSites V q t m

end InfinitaryCombinatorics.PCF
