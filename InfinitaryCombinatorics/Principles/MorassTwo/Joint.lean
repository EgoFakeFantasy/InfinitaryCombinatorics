import InfinitaryCombinatorics.Principles.MorassTwo.Projection

/-! # Simultaneous reduction at a limit

A finite diagram involving any mixture of levels, points and arrows
comes from one earlier stage above any given bound. Incidence and
composition are reflected along the same witness, even at the top.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c : X}

/-- Three sorts of requests. A level is strictly below the truncation.
Points and arrows can lie at the truncation itself. -/
inductive Request (M : MorassDiagram X Y) where
  | level (i : X)
  | point (p : Point M)
  | arrow (e : Arrow M)

def Request.inside (a : X) : Request M → Prop
  | .level i => i < a
  | .point p => p.level ≤ a
  | .arrow e => e.dst ≤ a

namespace Embedding

def Covers (f : Embedding M a b) : Request M → Prop
  | .level i => ∃ x < a, f.level x = i
  | .point p => ∃ x : Point M, x.level ≤ a ∧ f.point x = p
  | .arrow e => ∃ x : Arrow M, x.dst ≤ a ∧ f.arrow x = e

theorem Covers.thenMap {p : Embedding M a b} {t : Embedding M b c} {r : Request M}
    (h : (p.thenMap t).Covers r) : t.Covers r := by
  cases r with
  | level i =>
    obtain ⟨x,hx,e⟩ := h
    exact ⟨p.level x,p.lt hx,(p.then_level t hx.le).symm.trans e⟩
  | point q =>
    obtain ⟨x,hx,e⟩ := h
    exact ⟨p.point x,p.point_le hx,(p.then_point t hx).symm.trans e⟩
  | arrow g =>
    obtain ⟨x,hx,e⟩ := h
    exact ⟨p.arrow x,p.arrow_le hx,(p.then_arrow t hx).symm.trans e⟩

variable (f : Embedding M a b)

theorem takes_iff {e : Arrow M} {p q : Point M}
    (he : e.dst ≤ a) (hp : p.level ≤ a) (hq : q.level ≤ a) :
    (f.arrow e).Takes (f.point p) (f.point q) ↔ e.Takes p q := by
  refine ⟨fun t => ?_,f.natural _ _ _ he⟩
  have l := f.strict.injOn hp (e.lt.le.trans he)
    ((f.point_level _ hp).symm.trans (t.1.trans (f.source _ he)))
  have r := e.takes_act p l
  have eq := t.unique (f.natural _ _ _ he r)
  exact (f.point_inj (p := q) (q := e.act p l) hq he eq).symm ▸ r

theorem composable_iff {e d : Arrow M} (he : e.dst ≤ a) (hd : d.dst ≤ a) :
    (f.arrow e).dst = (f.arrow d).src ↔ e.dst = d.src := by
  rw [f.target _ he,f.source _ hd]
  exact ⟨f.strict.injOn he (d.lt.le.trans hd), congrArg f.level⟩

theorem product_iff {e d t : Arrow M} (h : e.dst = d.src)
    (hd : d.dst ≤ a) (ht : t.dst ≤ a) :
    (∃ h', f.arrow t = (f.arrow e).thenMap (f.arrow d) h') ↔ t = e.thenMap d h := by
  obtain ⟨w,z⟩ := f.horizontal e d h hd
  constructor
  · rintro ⟨_,p⟩
    exact f.arrow_inj (e := t) (t := e.thenMap d h) ht hd (p.trans z.symm)
  rintro rfl
  exact ⟨w,z⟩

end Embedding

namespace Stages
variable {i j k : A} (S : Stages M A)

theorem cover (ik : i < k) (lim : ¬ ∃ j, LastBefore j k)
    {r : Request M} (h : r.inside (S.θ k)) :
    ∃ j, j < k ∧ ∃ f ∈ S.F j k, Embedding.Covers f r := by
  cases r with
  | level x => exact S.level_cover ik lim x h
  | point p => exact S.point_cover ik lim p h
  | arrow e => exact S.arrow_cover ik lim e h

/-- Retain an entire specified incoming embedding as well as the finite
requests. The common final factor can always start strictly later. -/
theorem finite_factor (ik : i < k) (lim : ¬ ∃ j, LastBefore j k)
    {f} (hf : f ∈ S.F i k) (s : Set (Request M)) (hs : s.Finite)
    (inside : ∀ r ∈ s, Request.inside (S.θ k) r) :
    ∃ j, i < j ∧ j < k ∧ ∃ g ∈ S.F j k, ∃ p ∈ S.F i j,
      f = Embedding.thenMap p g ∧ ∀ r ∈ s, Embedding.Covers g r := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨j,ij,jk,g,hg,p,hp,_,_,e,_⟩ := S.directed ik lim hf hf
    exact ⟨j,ij,jk,g,hg,p,hp,e,fun _ h => (notMem_empty _ h).elim⟩
  | @insert r s _ _ ih =>
    obtain ⟨j,ij,jk,g,hg,p,hp,ef,c⟩ := ih (fun x hx => inside x (mem_insert_of_mem _ hx))
    obtain ⟨l,lk,t,ht,ct⟩ := S.cover ik lim (inside r (mem_insert _ _))
    obtain ⟨u,ju,_,uk,b,hb,v,hv,w,_,rfl,rfl⟩ := S.mixed jk lk lim hg ht
    refine ⟨u,ij.trans ju,uk,b,hb,_,S.compose ij ju hp hv,ef.trans (p.assoc v b).symm,?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | h
    · exact ct.thenMap
    exact (c x h).thenMap

/-- Read back a composable pair of arrows and its three incident points
along one embedding. The incoming embedding `f` also factors through it.
The composed arrow and the composite point action use exactly these
same witnesses. -/
theorem common_square (ik : i < k) (lim : ¬ ∃ j, LastBefore j k)
    {f} (hf : f ∈ S.F i k)
    {e d : Arrow M} {p q r : Point M} (u : e.Takes p q) (v : d.Takes q r)
    (h : e.dst = d.src) (hd : d.dst ≤ S.θ k) :
    ∃ j, i < j ∧ j < k ∧ ∃ g ∈ S.F j k, ∃ t ∈ S.F i j, f = Embedding.thenMap t g ∧
      ∃ (a b : Arrow M) (x y z : Point M), b.dst ≤ S.θ j ∧
        a.Takes x y ∧ b.Takes y z ∧
        g.arrow a = e ∧ g.arrow b = d ∧ g.point x = p ∧ g.point y = q ∧ g.point z = r ∧
        ∃ l : a.dst = b.src, g.arrow (a.thenMap b l) = e.thenMap d h ∧
          (a.thenMap b l).Takes x z := by
  let s : Set (Request M) := {.arrow e,.arrow d,.point p,.point q,.point r}
  have he := h.trans_le (d.lt.le.trans hd)
  have inside : ∀ z ∈ s, Request.inside (S.θ k) z := by
    intro z hz
    simp only [s,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact he
    · exact hd
    · exact u.1.trans_le (e.lt.le.trans he)
    · exact u.2.1.trans_le he
    exact v.2.1.trans_le hd
  have fin : s.Finite := by
    exact ((((finite_singleton _).insert _).insert _).insert _).insert _
  obtain ⟨j,ij,jk,g,hg,t,ht,w,c⟩ := S.finite_factor ik lim hf s fin inside
  obtain ⟨a,ha,ea⟩ := c (.arrow e) (by simp [s])
  obtain ⟨b,hb,eb⟩ := c (.arrow d) (by simp [s])
  obtain ⟨x,hx,ex⟩ := c (.point p) (by simp [s])
  obtain ⟨y,hy,ey⟩ := c (.point q) (by simp [s])
  obtain ⟨z,hz,ez⟩ := c (.point r) (by simp [s])
  subst e d p q r
  have m := (g.takes_iff ha hx hy).mp u
  have n := (g.takes_iff hb hy hz).mp v
  have l := (g.composable_iff ha hb).mp h
  obtain ⟨_,d⟩ := g.horizontal a b l hb
  exact ⟨j,ij,jk,g,hg,t,ht,w,a,b,x,y,z,hb,m,n,rfl,rfl,rfl,rfl,rfl,l,d,m.trans n l⟩

variable [WellFoundedLT X] [WellFoundedLT A] [WellFoundedLT Y]
  [OrderBot X] [OrderTop X] [OrderTop A]
variable {S} {κ : Cardinal.{u}}

/-- With the sizes in place, no incoming map needs to be supplied. -/
theorem Simplified.finite_cover (h : S.Simplified κ)
    (ik : i < k) (lim : ¬ ∃ j, LastBefore j k)
    (s : Set (Request M)) (hs : s.Finite)
    (inside : ∀ r ∈ s, Request.inside (S.θ k) r) :
    ∃ j, i < j ∧ j < k ∧ ∃ g ∈ S.F j k, ∀ r ∈ s, Embedding.Covers g r := by
  obtain ⟨f,hf⟩ := h.nonempty ik
  obtain ⟨j,ij,jk,g,hg,_,_,_,c⟩ := S.finite_factor ik lim hf s hs inside
  exact ⟨j,ij,jk,g,hg,c⟩

end Stages
end InfinitaryCombinatorics.MorassTwo
