import Formalizations.KatetovMaximalMADSplitting.Blocks

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set

variable {P : Submonoid MapClass} {M : MapSystem P} (D : ExtensionData P M)

abbrev NormalForm := List (Block D) × P

noncomputable def NormalForm.map (a : NormalForm D) : MapClass :=
  (a.1.map (Block.map D)).prod * a.2.val

noncomputable def formCons (b : Block D) (a : NormalForm D) : NormalForm D :=
  (b::a.1,a.2)

noncomputable def formOld (r : P) : NormalForm D := ([],r)

theorem normalForm_cons (b : Block D) (a : NormalForm D) :
    NormalForm.map D (formCons D b a) = b.map * NormalForm.map D a := by
  simp only [NormalForm.map,formCons,List.map_cons,List.prod_cons,mul_assoc]

theorem normalForm_old (r : P) : NormalForm.map D (formOld D r) = r.val := by
  simp [NormalForm.map,formOld]

theorem normalForm_mul (a b : NormalForm D) : ∃ c : NormalForm D,
    NormalForm.map D c = NormalForm.map D a * NormalForm.map D b := by
  rcases a with ⟨l,r⟩
  rcases b with ⟨m,t⟩
  cases m with
  | nil =>
    refine ⟨(l,r*t),?_⟩
    simp [NormalForm.map,mul_assoc]
  | cons b bs =>
    obtain ⟨c,hc⟩ := Block.left_mul D r b
    refine ⟨(l++c::bs,t),?_⟩
    simp only [NormalForm.map,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
    rw [← hc]
    simp only [mul_assoc]

/-- The actual submonoid of evaluated block normal forms. -/
noncomputable def extendedMonoid : Submonoid MapClass where
  carrier := range (NormalForm.map D)
  one_mem' := ⟨formOld D 1,normalForm_old D 1⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact normalForm_mul D a b

theorem MapClass.range_mul_almost_left (p q : MapClass) :
    AlmostSubset (range (p*q).repr) (range p.repr) :=
  (MapClass.range_mul p q).1.trans (almostSubset_of_subset (image_subset_range _ _))

theorem MapClass.overlap_mono {p q p' q' : MapClass}
    (hi : (range p.repr ∩ range q.repr).Infinite)
    (hp : AlmostSubset (range p.repr) (range p'.repr))
    (hq : AlmostSubset (range q.repr) (range q'.repr)) :
    (range p'.repr ∩ range q'.repr).Infinite := by
  apply AlmostSubset.infinite _ hi
  exact (hp.union hq).subset (by
    intro n hn
    by_cases hh : n ∈ range p'.repr
    · exact Or.inr ⟨hn.1.2,fun h => hn.2 ⟨hh,h⟩⟩
    · exact Or.inl ⟨hn.1.1,hh⟩)

theorem MapClass.overlap_cancel (p q r : MapClass)
    (h : (range (p*q).repr ∩ range (p*r).repr).Infinite) :
    (range q.repr ∩ range r.repr).Infinite := by
  have h' := SetEqFin.infinite_iff (SetEqFin.inter (MapClass.range_mul p q) (MapClass.range_mul p r)) |>.mp h
  rw [← image_inter p.strictMono_repr.injective] at h'
  exact Infinite.of_image _ h'

theorem normalForm_nonempty_ne_one (b : Block D) (a : NormalForm D) :
    NormalForm.map D (formCons D b a) ≠ 1 := by
  intro he
  rw [normalForm_cons] at he
  exact Block.ne_one D b (MapClass.mul_eq_one_left he)

theorem normalForm_old_ne_cons (r : P) (b : Block D) (a : NormalForm D) :
    NormalForm.map D (formOld D r) ≠ NormalForm.map D (formCons D b a) := by
  intro he
  rw [normalForm_old,normalForm_cons] at he
  have hi : (range r.val.repr ∩ range (b.map * NormalForm.map D a).repr).Infinite := by
    rw [← he,inter_self]
    exact infinite_range_of_injective r.val.strictMono_repr.injective
  have hI := MapClass.overlap_mono hi (AlmostSubset.refl _) (MapClass.range_mul_almost_left _ _)
  obtain ⟨b',hb'⟩ := Block.compare_old D r b hI
  rw [hb',mul_assoc] at he
  have h : 1 = b'.map * NormalForm.map D a := by
    apply MapClass.left_cancel r.val
    simpa only [mul_one] using he
  exact Block.ne_one D b' (MapClass.mul_eq_one_left h.symm)

theorem normalForm_injective : Function.Injective (NormalForm.map D) := by
  intro a b he
  rcases a with ⟨l,r⟩
  rcases b with ⟨m,t⟩
  induction l generalizing m with
  | nil =>
    cases m with
    | nil =>
      have h : r = t := Subtype.ext (by simpa [NormalForm.map] using he)
      subst t
      rfl
    | cons b bs =>
      exact False.elim (normalForm_old_ne_cons D r b (bs,t) he)
  | cons a as ih =>
    cases m with
    | nil =>
      exact False.elim (normalForm_old_ne_cons D t a (as,r) he.symm)
    | cons b bs =>
      change NormalForm.map D (formCons D a (as,r)) =
        NormalForm.map D (formCons D b (bs,t)) at he
      rw [normalForm_cons,normalForm_cons] at he
      have hi : (range (a.map * NormalForm.map D (as,r)).repr ∩
          range (b.map * NormalForm.map D (bs,t)).repr).Infinite := by
        rw [he,inter_self]
        exact infinite_range_of_injective (MapClass.strictMono_repr _).injective
      have hI := MapClass.overlap_mono hi (MapClass.range_mul_almost_left _ _)
        (MapClass.range_mul_almost_left _ _)
      have hab : a = b := by
        by_contra hne
        exact hI (Block.range_disjoint D hne)
      subst b
      have ht := MapClass.left_cancel _ _ _ he
      obtain h := ih bs ht
      exact congrArg (formCons D a) h


theorem normalForm_compare (a b : NormalForm D)
    (hi : (range (NormalForm.map D a).repr ∩ range (NormalForm.map D b).repr).Infinite) :
    (∃ c : NormalForm D, NormalForm.map D a = NormalForm.map D b * NormalForm.map D c) ∨
    (∃ c : NormalForm D, NormalForm.map D b = NormalForm.map D a * NormalForm.map D c) := by
  rcases a with ⟨l,r⟩
  rcases b with ⟨m,t⟩
  induction l generalizing m with
  | nil =>
    cases m with
    | nil =>
      change (range (NormalForm.map D (formOld D r)).repr ∩ range
        (NormalForm.map D (formOld D t)).repr).Infinite at hi
      rw [normalForm_old,normalForm_old,← D.compatible r,← D.compatible t] at hi
      rcases M.compare r t hi with ⟨q,hq⟩|⟨q,hq⟩
      · left
        refine ⟨formOld D q,?_⟩
        simpa only [formOld,NormalForm.map,List.map_nil,List.prod_nil,one_mul,Submonoid.coe_mul] using congrArg Subtype.val hq
      · right
        refine ⟨formOld D q,?_⟩
        simpa only [formOld,NormalForm.map,List.map_nil,List.prod_nil,one_mul,Submonoid.coe_mul] using congrArg Subtype.val hq
    | cons b bs =>
      change (range (NormalForm.map D (formOld D r)).repr ∩ range
        (NormalForm.map D (formCons D b (bs,t))).repr).Infinite at hi
      rw [normalForm_old,normalForm_cons] at hi
      have hI := MapClass.overlap_mono hi (AlmostSubset.refl _) (MapClass.range_mul_almost_left _ _)
      obtain ⟨b',hb'⟩ := Block.compare_old D r b hI
      right
      refine ⟨formCons D b' (bs,t),?_⟩
      change NormalForm.map D (formCons D b (bs,t)) =
        NormalForm.map D (formOld D r) * NormalForm.map D (formCons D b' (bs,t))
      rw [normalForm_cons,normalForm_cons,normalForm_old,hb',mul_assoc]
  | cons a as ih =>
    cases m with
    | nil =>
      change (range (NormalForm.map D (formCons D a (as,r))).repr ∩
        range (NormalForm.map D (formOld D t)).repr).Infinite at hi
      rw [normalForm_old,normalForm_cons] at hi
      have hI := MapClass.overlap_mono (by simpa [inter_comm] using hi)
        (AlmostSubset.refl _) (MapClass.range_mul_almost_left _ _)
      obtain ⟨a',ha'⟩ := Block.compare_old D t a hI
      left
      refine ⟨formCons D a' (as,r),?_⟩
      change NormalForm.map D (formCons D a (as,r)) =
        NormalForm.map D (formOld D t) * NormalForm.map D (formCons D a' (as,r))
      rw [normalForm_cons,normalForm_cons,normalForm_old,ha',mul_assoc]
    | cons b bs =>
      change (range (NormalForm.map D (formCons D a (as,r))).repr ∩
        range (NormalForm.map D (formCons D b (bs,t))).repr).Infinite at hi
      rw [normalForm_cons,normalForm_cons] at hi
      have hI := MapClass.overlap_mono hi (MapClass.range_mul_almost_left _ _)
        (MapClass.range_mul_almost_left _ _)
      have hab : a = b := by
        by_contra hne
        exact hI (Block.range_disjoint D hne)
      subst b
      obtain ⟨c,hc⟩|⟨c,hc⟩ := ih bs (MapClass.overlap_cancel _ _ _ hi)
      · left
        refine ⟨c,?_⟩
        change NormalForm.map D (formCons D a (as,r)) =
          NormalForm.map D (formCons D a (bs,t)) * NormalForm.map D c
        rw [normalForm_cons,normalForm_cons,mul_assoc,hc]
      · right
        refine ⟨c,?_⟩
        change NormalForm.map D (formCons D a (bs,t)) =
          NormalForm.map D (formCons D a (as,r)) * NormalForm.map D c
        rw [normalForm_cons,normalForm_cons,mul_assoc,hc]

theorem extendedMonoid_compare (p q : extendedMonoid D)
    (hi : (range p.val.repr ∩ range q.val.repr).Infinite) :
    (∃ r : extendedMonoid D, p = q*r) ∨ (∃ r : extendedMonoid D, q = p*r) := by
  obtain ⟨a,ha⟩ := p.property
  obtain ⟨b,hb⟩ := q.property
  obtain ⟨c,hc⟩|⟨c,hc⟩ := normalForm_compare D a b (by simpa [ha,hb] using hi)
  · left
    refine ⟨⟨NormalForm.map D c,⟨c,rfl⟩⟩,Subtype.ext ?_⟩
    simpa only [ha,hb,Submonoid.coe_mul] using hc
  · right
    refine ⟨⟨NormalForm.map D c,⟨c,rfl⟩⟩,Subtype.ext ?_⟩
    simpa only [ha,hb,Submonoid.coe_mul] using hc


/-- The right-divisibility relation on the actual evaluated normal forms. -/
def RightDivides (d a : NormalForm D) : Prop :=
  ∃ x : NormalForm D, NormalForm.map D a = NormalForm.map D x * NormalForm.map D d

theorem rightDivides_refl (a : NormalForm D) : RightDivides D a a :=
  ⟨formOld D 1,by simp [normalForm_old]⟩

theorem rightDivides_trans {a b c : NormalForm D}
    (ha : RightDivides D a b) (hb : RightDivides D b c) : RightDivides D a c := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := normalForm_mul D y x
  exact ⟨z,by rw [hy,hx,hz,mul_assoc]⟩

theorem rightDivides_old_iff (q : P) (a : NormalForm D) :
    RightDivides D (formOld D q) a ↔ ∃ r : P, a.2 = r*q := by
  constructor
  · rintro ⟨⟨l,r⟩,he⟩
    have h : NormalForm.map D a = NormalForm.map D (l,r*q) := by
      simpa [NormalForm.map,formOld,mul_assoc] using he
    exact ⟨r,congrArg Prod.snd (normalForm_injective D h)⟩
  · rintro ⟨r,hr⟩
    refine ⟨(a.1,r),?_⟩
    rw [normalForm_old]
    simp [NormalForm.map,hr,mul_assoc]

theorem rightDivides_nonempty_iff (b : Block D) (bs : List (Block D))
    (q : P) (a : NormalForm D) :
    RightDivides D (b::bs,q) a ↔
      ∃ l : List (Block D), ∃ t : P, ∃ c : Block D,
        c.map = t.val*b.map ∧ a = (l++c::bs,q) := by
  constructor
  · rintro ⟨⟨l,t⟩,he⟩
    obtain ⟨c,hc⟩ := Block.left_mul D t b
    refine ⟨l,t,c,hc.symm,normalForm_injective D ?_⟩
    simp only [NormalForm.map,List.map_append,List.prod_append,List.map_cons,List.prod_cons] at he ⊢
    rw [he,← hc]
    simp [mul_assoc]
  · rintro ⟨l,t,c,hc,rfl⟩
    refine ⟨(l,t),?_⟩
    simp only [NormalForm.map,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    rw [hc]
    simp [mul_assoc]

/-- Old elements cannot acquire any right divisor with a new block. -/
theorem rightDivides_old_only {d : NormalForm D} {p : P}
    (h : RightDivides D d (formOld D p)) :
    ∃ q : P, d = formOld D q := by
  rcases d with ⟨l,q⟩
  cases l with
  | nil => exact ⟨q,rfl⟩
  | cons b bs =>
    obtain ⟨l,t,c,hc,he⟩ := (rightDivides_nonempty_iff D b bs q (formOld D p)).mp h
    have hl := congrArg (fun a : NormalForm D => a.1.length) he
    simp [formOld] at hl

/-- Old right divisors stay old, and their old greatest divisor remains
greatest even in the enlarged monoid. -/
theorem rightGCD_old (p q : P) :
    RightDivides D (formOld D (M.gcd p q)) (formOld D p) ∧
    RightDivides D (formOld D (M.gcd p q)) (formOld D q) ∧
    ∀ d, RightDivides D d (formOld D p) → RightDivides D d (formOld D q) →
      RightDivides D d (formOld D (M.gcd p q)) := by
  obtain ⟨a,b,ha,hb⟩ := M.gcd_divides p q
  refine ⟨(rightDivides_old_iff D _ _).mpr ⟨a,ha⟩,
    (rightDivides_old_iff D _ _).mpr ⟨b,hb⟩,?_⟩
  intro d hp hq
  obtain ⟨e,rfl⟩ := rightDivides_old_only D hp
  exact (rightDivides_old_iff D _ _).mpr
    (M.gcd_greatest p q e ((rightDivides_old_iff D _ _).mp hp)
      ((rightDivides_old_iff D _ _).mp hq))

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
