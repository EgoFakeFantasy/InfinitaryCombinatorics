import InfinitaryCombinatorics.Principles.Morass

/-! Initial segments and transition maps of a simplified gap-one morass.
Compare Irrgang, Forcings constructed along morasses, §2, Lemmas 2.1–2.2.
Labels form initial segments of one well order. -/
namespace InfinitaryCombinatorics.MorassDiagram
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y] (M : MorassDiagram X Y)

def Initial : Prop := ∀ i, IsLowerSet (M.L i)

/-- If a successor map sends a point back into the old level, it fixes
the entire initial segment ending there. -/
theorem step_agree (hl : M.Initial) {i j f g x} (h : LastBefore i j)
    (hf : f ∈ M.F i j) (hg : g ∈ M.F i j) (hx : x ∈ M.L i) (he : f x = g x) :
    EqOn f g (Iic x) := by
  obtain ⟨s, _, hout, cases⟩ := M.successor h
  intro z hz
  have hzi := hl i hz hx
  have fixed (t) (ht : t ∈ M.F i j) (hm : t x ∈ M.L i) : t z = z := by
    have htz := hl i ((M.strict ht).monotoneOn hzi hx hz) hm
    rcases cases t ht with hid | hs
    · exact hid hzi
    · rw [hs hzi] at htz ⊢
      exact (hout z hzi).resolve_right (not_not.mpr htz)
  by_cases hm : f x ∈ M.L i
  · exact (fixed f hf hm).trans (fixed g hg (he ▸ hm)).symm
  have h₁ := (cases f hf).resolve_left (fun h => hm (by rw [h hx]; exact hx))
  have h₂ := (cases g hg).resolve_left (fun h => hm (by rw [he, h hx]; exact hx))
  exact (h₁ hzi).trans (h₂ hzi).symm

variable [WellFoundedLT X]

theorem agree (hl : M.Initial) {j : X} : ∀ {i f g x}, i < j →
    f ∈ M.F i j → g ∈ M.F i j → x ∈ M.L i → f x = g x → EqOn f g (Iic x) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i f g x hij hf hg hx he
    by_cases h : ∃ k, LastBefore k j
    · obtain ⟨k, hk⟩ := h
      rcases (hk.2 i hij).eq_or_lt with rfl | hik
      · exact M.step_agree hl hk hf hg hx he
      obtain ⟨p, hp, u, hu, ef⟩ := M.factor hik hk.1 hf
      obtain ⟨q, hq, v, hv, eg⟩ := M.factor hik hk.1 hg
      have huv : u (p x) = v (q x) := (ef hx).symm.trans (he.trans (eg hx))
      have ep := M.step_unique hk hu hv (M.maps hp hx) (M.maps hq hx) huv
      rw [← ep] at huv
      intro z hz
      have hzi := hl i hz hx
      have ez := ih k hk.1 hik hp hq hx ep hz
      have hle : p z ≤ p x := (M.strict hp).monotoneOn hzi hx hz
      exact (ef hzi).trans ((M.step_agree hl hk hu hv (M.maps hp hx) huv hle).trans
        ((congrArg v ez).trans (eg hzi).symm))
    · obtain ⟨k, hik, hkj, u, hu, p, hp, q, hq, ef, eg⟩ := M.directed hij h hf hg
      have ep := (M.strict hu).injOn (M.maps hp hx) (M.maps hq hx)
        ((ef hx).symm.trans (he.trans (eg hx)))
      intro z hz
      have hzi := hl i hz hx
      exact (ef hzi).trans ((congrArg u (ih k hkj hik hp hq hx ep hz)).trans (eg hzi).symm)

variable {M} {i j k : X} {x y z : Y}

omit [WellFoundedLT X] in
noncomputable def Edge.pi (h : M.Edge i x j y) (w : Y) : Y := by
  classical
  exact if w ≤ x then Classical.choose h.2.2 w else y

theorem Edge.pi_eq (h : M.Edge i x j y) (hl : M.Initial) {f} (hf : f ∈ M.F i j)
    (he : f x = y) : EqOn h.pi f (Iic x) := by
  obtain ⟨hu, hu'⟩ := Classical.choose_spec h.2.2
  intro w hw
  unfold pi
  rw [if_pos (show w ≤ x from hw)]
  exact M.agree hl h.1 hu hf h.2.1 (hu'.trans he.symm) hw

theorem Edge.pi_strict (h : M.Edge i x j y) (hl : M.Initial) :
    StrictMonoOn h.pi (Iic x) := by
  obtain ⟨f,hf,he⟩ := h.2.2
  intro a ha b hb hab
  rw [h.pi_eq hl hf he ha, h.pi_eq hl hf he hb]
  exact M.strict hf (hl i ha h.2.1) (hl i hb h.2.1) hab

theorem Edge.pi_tip (h : M.Edge i x j y) (hl : M.Initial) : h.pi x = y := by
  obtain ⟨f,hf,he⟩ := h.2.2
  exact (h.pi_eq hl hf he le_rfl).trans he

theorem Edge.pi_le (h : M.Edge i x j y) (hl : M.Initial) {w} (hw : w ≤ x) : h.pi w ≤ y :=
  ((h.pi_strict hl).monotoneOn hw le_rfl hw).trans_eq (h.pi_tip hl)

theorem Edge.restrict (h : M.Edge i x j y) (hl : M.Initial) {w} (hw : w ≤ x) :
    M.Edge i w j (h.pi w) := by
  obtain ⟨f,hf,he⟩ := h.2.2
  exact ⟨h.1, hl i hw h.2.1, f, hf, (h.pi_eq hl hf he hw).symm⟩

theorem Edge.pi_restrict (h : M.Edge i x j y) (hl : M.Initial) {w} (hw : w ≤ x) :
    EqOn (h.restrict hl hw).pi h.pi (Iic w) := by
  obtain ⟨f,hf,he⟩ := h.2.2
  intro v hv
  exact ((h.restrict hl hw).pi_eq hl hf (h.pi_eq hl hf he hw).symm hv).trans
    (h.pi_eq hl hf he (le_trans hv hw)).symm

theorem Edge.pi_comp (h : M.Edge i x j y) (t : M.Edge j y k z) (hl : M.Initial) :
    EqOn (M.trans h t).pi (t.pi ∘ h.pi) (Iic x) := by
  obtain ⟨f,hf,ef⟩ := h.2.2
  obtain ⟨g,hg,eg⟩ := t.2.2
  obtain ⟨u,hu,eu⟩ := M.compose h.1 t.1 hf hg
  have e : u x = z := (eu h.2.1).trans ((congrArg g ef).trans eg)
  intro w hw
  rw [(M.trans h t).pi_eq hl hu e hw, eu (hl i hw h.2.1), Function.comp_apply,
    Function.comp_apply, t.pi_eq hl hg eg (h.pi_le hl hw), h.pi_eq hl hf ef hw]

/-- All labels up to a limit node occur in the images of its predecessor
maps, even when the source level must be above a given bound. -/
theorem pi_cover (hl : M.Initial) (hij : i < j) (hj : ¬ ∃ k, LastBefore k j)
    (hy : y ∈ M.L j) (z : Y) :
    z ≤ y ↔ ∃ k, i < k ∧ ∃ x, ∃ h : M.Edge k x j y, ∃ w ≤ x, h.pi w = z := by
  constructor
  · intro hz
    obtain ⟨a, _, ha, f, hf, ef⟩ := M.ancestor hij hy
    obtain ⟨b, _, hb, g, hg, eg⟩ := M.ancestor hij (hl j hz hy)
    obtain ⟨k,hik,hkj,u,hu,p,hp,q,hq,ep,eq⟩ := M.directed hij hj hf hg
    have he : u (p a) = y := (ep ha).symm.trans ef
    have he' : u (q b) = z := (eq hb).symm.trans eg
    have hw : q b ≤ p a := le_of_not_gt fun h =>
      hz.not_gt (he ▸ he' ▸ M.strict hu (M.maps hp ha) (M.maps hq hb) h)
    let t : M.Edge k (p a) j y := ⟨hkj, M.maps hp ha, u, hu, he⟩
    exact ⟨k, hik, p a, t, q b, hw, (t.pi_eq hl hu he hw).trans he'⟩
  · rintro ⟨_, _, _, h, _, hw, rfl⟩
    exact h.pi_le hl hw

end InfinitaryCombinatorics.MorassDiagram
