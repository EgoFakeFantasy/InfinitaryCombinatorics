import InfinitaryCombinatorics.Principles.SimplifiedMorass

/-! # Rows, points and arrows in a single gap-one diagram

Arrows remember their endpoints. Two representatives of a lower morass
map that agree on its source give exactly the same arrow. Thus cardinal
bounds on the arrows use the existing `MorassDiagram.restrictions`.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable (M : MorassDiagram X Y)

/-- A label with its level. -/
@[ext] structure Point where
  level : X
  val : Y
  mem : val ∈ M.L level

/-- A critical point of the lower diagram. Only levels with a successor
are tested. The top of a truncated diagram has no split requirement. -/
def Point.IsSplit {M : MorassDiagram X Y} (p : Point M) : Prop :=
  ∃ j, LastBefore p.level j ∧ ∃ f ∈ M.F p.level j,
    EqOn f id (Iio p.val) ∧ f p.val ∉ M.L p.level

/-- A member of a lower family, with a canonical extension by the identity
off its source. This extension is not required to belong to `M.F`. -/
structure Arrow where
  src : X
  dst : X
  lt : src < dst
  fn : Y → Y
  rep : ∃ f ∈ M.F src dst, EqOn fn f (M.L src)
  outside : ∀ x, x ∉ M.L src → fn x = x

namespace Arrow
variable {M} {i j k : X} {x y : Y} {f : Y → Y}

def ofMap (ij : i < j) (hf : f ∈ M.F i j) : Arrow M := by
  classical
  exact ⟨i,j,ij,(M.L i).piecewise f id,
    ⟨f,hf,fun _ h => piecewise_eq_of_mem _ _ _ h⟩,fun _ h => piecewise_eq_of_notMem _ _ _ h⟩

theorem ofMap_apply (ij : i < j) (hf : f ∈ M.F i j) (hx : x ∈ M.L i) :
    (ofMap ij hf).fn x = f x := by
  classical
  exact piecewise_eq_of_mem _ _ _ hx

theorem ext {a b : Arrow M} (s : a.src = b.src) (t : a.dst = b.dst)
    (h : EqOn a.fn b.fn (M.L a.src)) : a = b := by
  have e : a.fn = b.fn := by
    funext z
    by_cases m : z ∈ M.L a.src
    · exact h m
    exact (a.outside z m).trans (b.outside z (s ▸ m)).symm
  cases a
  cases b
  cases s
  cases t
  cases e
  rfl

theorem maps (a : Arrow M) : MapsTo a.fn (M.L a.src) (M.L a.dst) := by
  obtain ⟨g,hg,e⟩ := a.rep
  intro z hz
  rw [e hz]
  exact M.maps hg hz

theorem strict (a : Arrow M) : StrictMonoOn a.fn (M.L a.src) := by
  obtain ⟨g,hg,e⟩ := a.rep
  intro v hv w hw h
  rw [e hv,e hw]
  exact M.strict hg hv hw h

/-- `p` and `q` are the source and image of a point on the indicated arrow. -/
def Takes (a : Arrow M) (p q : Point M) : Prop :=
  p.level = a.src ∧ q.level = a.dst ∧ a.fn p.val = q.val

theorem Takes.unique {a : Arrow M} {p q r : Point M} (e : a.Takes p q)
    (d : a.Takes p r) : q = r :=
  Point.ext (e.2.1.trans d.2.1.symm) (e.2.2.symm.trans d.2.2)

def act (a : Arrow M) (p : Point M) (h : p.level = a.src) : Point M :=
  ⟨a.dst, a.fn p.val, a.maps (h ▸ p.mem)⟩

theorem takes_act (a : Arrow M) (p : Point M) (h : p.level = a.src) :
    a.Takes p (a.act p h) := ⟨h,rfl,rfl⟩

/-- Horizontal composition in the lower diagram, in diagram order. -/
def thenMap (a b : Arrow M) (h : a.dst = b.src) : Arrow M := by
  classical
  refine ⟨a.src,b.dst,a.lt.trans (h.symm ▸ b.lt),
    (M.L a.src).piecewise (b.fn ∘ a.fn) id,?_,fun _ m => piecewise_eq_of_notMem _ _ _ m⟩
  obtain ⟨f,hf,ef⟩ := a.rep
  obtain ⟨g,hg,eg⟩ := b.rep
  obtain ⟨k,hk,e⟩ := M.compose a.lt (show a.dst < b.dst from h.symm ▸ b.lt)
    hf (show g ∈ M.F a.dst b.dst from h.symm ▸ hg)
  refine ⟨k,hk,fun z hz => ?_⟩
  rw [piecewise_eq_of_mem _ _ _ hz,e hz,Function.comp_apply,Function.comp_apply,
      eg (h ▸ a.maps hz),ef hz]

theorem thenMap_apply (a b : Arrow M) (h : a.dst = b.src) (hx : x ∈ M.L a.src) :
    (a.thenMap b h).fn x = b.fn (a.fn x) := by
  classical
  exact piecewise_eq_of_mem _ _ _ hx

theorem Takes.trans {a b : Arrow M} {p q r : Point M}
    (e : a.Takes p q) (d : b.Takes q r) (h : a.dst = b.src) :
    (a.thenMap b h).Takes p r := by
  refine ⟨e.1,d.2.1,?_⟩
  rw [thenMap_apply _ _ h (e.1 ▸ p.mem), e.2.2, d.2.2]

theorem assoc (a b c : Arrow M) (h : a.dst = b.src) (l : b.dst = c.src) :
    (a.thenMap b h).thenMap c l = a.thenMap (b.thenMap c l) h := by
  refine ext ?_ ?_ ?_
  · rfl
  · rfl
  intro z hz
  rw [thenMap_apply (a.thenMap b h) c l hz,thenMap_apply a b h hz,
      thenMap_apply a (b.thenMap c l) h hz,thenMap_apply b c l (h ▸ a.maps hz)]

theorem factor (a : Arrow M) (l : a.src < j) (r : j < a.dst) :
    ∃ b c : Arrow M, b.src = a.src ∧ b.dst = j ∧ c.src = j ∧ c.dst = a.dst ∧
      ∃ h : b.dst = c.src, a = b.thenMap c h := by
  obtain ⟨f,hf,ef⟩ := a.rep
  obtain ⟨g,hg,t,ht,e⟩ := M.factor l r hf
  refine ⟨ofMap l hg,ofMap r ht,rfl,rfl,rfl,rfl,rfl,ext rfl rfl ?_⟩
  intro z hz
  refine (ef hz).trans ((e hz).trans ?_)
  exact (ofMap_apply r ht (M.maps hg hz)).symm.trans
    ((congrArg (ofMap r ht).fn (ofMap_apply l hg hz).symm).trans
      (thenMap_apply (ofMap l hg) (ofMap r ht) rfl hz).symm)

def fibre (M : MorassDiagram X Y) (i j : X) : Set (Arrow M) :=
  {a | a.src = i ∧ a.dst = j}

theorem fibre_card (ij : i < j) :
    #(fibre M i j) = #(M.restrictions i j) := by
  classical
  have build (g : M.restrictions i j) :
      ∃ a : fibre M i j, ∀ x : M.L i, a.val.fn x.val = g.val x := by
    obtain ⟨g,f,hf,rfl⟩ := g
    exact ⟨⟨ofMap ij hf,rfl,rfl⟩,fun x => ofMap_apply ij hf x.property⟩
  choose F e using build
  apply Cardinal.mk_congr (Equiv.ofBijective F ?_).symm
  constructor
  · intro g t h
    apply Subtype.ext
    funext x
    exact (e g x).symm.trans ((congrArg (fun a => a.val.fn x.val) h).trans (e t x))
  rintro ⟨a,rfl,rfl⟩
  obtain ⟨f,hf,ef⟩ := a.rep
  let g : M.restrictions a.src a.dst := ⟨fun x => f x.val,f,hf,rfl⟩
  refine ⟨g,Subtype.ext (ext (F g).property.1 (F g).property.2 ?_)⟩
  intro z hz
  have h : z ∈ M.L a.src := (F g).property.1 ▸ hz
  exact (e g ⟨z,h⟩).trans (ef h).symm

end Arrow
end InfinitaryCombinatorics.MorassTwo
