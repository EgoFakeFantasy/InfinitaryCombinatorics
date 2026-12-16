import InfinitaryCombinatorics.PCF.MenuAssembly

/-!
# Realize each assigned rank on the new, padded ambient column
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

theorem FloorProfiles.unpadded (w : FloorProfiles k i J r g) (hi : δ < k i) (m : ℕ) :
    J.Eventually fun l => menuData k g (menuLow m l) = (g m l).cof ∧
      δ < (g m l).cof ∧ (g m l).cof < k l := by
  apply J.eventually_mono (J.eventually_and (w.low m) (w.large m _ hi))
  rintro l ⟨⟨hl,hk⟩,hd⟩
  refine ⟨?_,hd,hk⟩
  change max (Order.succ δ) (endpointCofs (g m) l) = _
  rw [hl,max_eq_right (Order.succ_le_of_lt hd)]

theorem FloorProfiles.column (w : FloorProfiles k i J r g)
    (p : MenuAtlas k i g F) (hi : δ < k i) (m : ℕ) :
    HasTrueCofinality (frame (menuData k g ∘ menuLow m) J) (length (finStep (k i) (r m+1))) := by
  apply tcf_of_eventual_eq (endpointCofs_regular _)
    (fun l => p.matrix.regular (menuLow m l)) w.proper
    (true_length_regular (endpointCofs_regular _) w.proper (w.actual m)) _ (w.actual m)
  exact J.eventually_mono (J.eventually_and (w.low m) (w.unpadded hi m))
    fun _ h' => h'.1.1.trans h'.2.1.symm

theorem MenuAtlas.push (p : MenuAtlas k i g F) (hp : J.IsProper)
    (s : Point δ → ((Point δ × ℕ) ⊕ (Point δ × ℕ)))
    (ht : HasTrueCofinality (frame (menuData k g ∘ s) J) (length τ)) :
    HasTrueCofinality (frame (menuData k g) (J.pushforward s)) (length τ) :=
  tcf_pushforward_of_small_fibres s (fun _ => rfl) p.matrix.regular
    (fun y => (mk_set_le {l | s l = y}).trans_lt (p.size y)) hp
    (true_length_regular (fun l => p.matrix.regular (s l)) hp ht) ht

theorem FloorProfiles.signed (w : FloorProfiles k i J r g)
    (p : MenuAtlas k i g F) (hi : δ < k i) (m : ℕ) :
    J.Eventually fun l => FloorPass (k i) F (r m) (menuLow m l) := by
  have hw := (p.matrix.system.readout_iff p.matrix.regular p.matrix.prog p.size w.proper
    (menuLow m)).mp (w.column p hi m)
  have ht := p.push w.proper (menuLow m) (w.column p hi m)
  have he := p.matrix.prior (w.proper.pushforward _) ht (r m)
    fun _ hq => finStep_strictMono _ (Nat.succ_lt_succ hq)
  exact J.eventually_and hw.1 he

end InfinitaryCombinatorics.PCF
