import InfinitaryCombinatorics.PCF.MenuBudget

/-!
# The retained coordinates are the actual, unpadded endpoint cofinalities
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

theorem MenuEvent.actual
    (hv : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N))
    {l : Point δ} (hl : l ∈ menuSites V q t m) :
    l ∈ Z ∧ m ≤ u (q l) ∧
      (menuData k g (menuLow m l) = (g m l).cof ∧ δ < (g m l).cof ∧ (g m l).cof < k l) ∧
      FloorPass (k i) F (r m) (menuLow m l) ∧
      menuRaw (menuSlot a m) l ∉ MenuHats (k i) F N := by
  have ht := hv.test l hl.1 hl.2.1
  exact ⟨ht.1,hl.2.2.trans ht.2.1,ht.2.2 m hl.2.2⟩

theorem SharedCutWitness.menu_column
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (p₀ : MenuAtlas k i g F) (h₀ : CutRowData k μ G C)
    (vp : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) r g)
    (hv : LeafCeiling Y V i e x q t (MenuEvent k i a g r Z q u F N)) (m : ℕ) :
    OnSupport (menuData k g) (menuPacket V q t m) (finStep (k i) (r m+1)) := by
  apply (onSupport_image_local (menuLow m) p₀.matrix.regular (menuSites V q t m)
    (fun l _ => (mk_set_le _).trans_lt (p₀.size (menuLow m l)))).mpr
  obtain ⟨D,hD,he⟩ := exists_ultrafilterDual_ideal_extending _ vp.proper
  have hr := (p₀.matrix.system.readout_iff p₀.matrix.regular p₀.matrix.prog
    p₀.size vp.proper (menuLow m)).mp (vp.column p₀ (h₀.large i) m)
  exact ⟨D,hD,fun hh => (hD.small_iff_not_eventually _).mp hh (he _ (w.menu_sites hv m)),
    (p₀.matrix.system.readout_iff p₀.matrix.regular p₀.matrix.prog p₀.size hD.1
      (menuLow m)).mpr ⟨he _ hr.1,fun _ h => he _ (hr.2 _ h)⟩⟩

end InfinitaryCombinatorics.PCF
