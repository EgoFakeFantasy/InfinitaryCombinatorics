import Formalizations.CHBracket.Second
import Formalizations.CHBracket.Decide

/-!
# Simultaneous transfer to actual ground rows

The first condition can be strengthened arbitrarily before the
transfer. A single ground prefix and a single realized tree work
at a given index, including for all children at every split.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

variable {L : Type} {s : WithTop M.Later} {q : M.Steps.P s}

def Realizable (F : Shape M.Steps ⊤ L s q) (b : L → Stage κ → M.C)
    (i : Stage κ) (p : P κ) : Prop :=
  ∃ v : M.Step s, v.base = p ∧ F.Realizes (fun a u => cone u ≤ b a i) v

theorem convert (F : Shape M.Steps ⊤ L s q) (b : L → Stage κ → M.C)
    (r : M.Star) (eq : r.base = (q : M.Step s).base)
    (h : F.Leaves (fun a (u : M.Star) => ∀ e : r.base = u.base,
      cone (⟨r,u,e⟩ : M.Square ⊤) ≤ M.second (b a))) :
    ∃ G : M.marks.Front s (⟨r,q,eq⟩ : M.Square s), G.Ready M.tower ∧
      ∀ v : Stage κ → M.Step s, G.Realizes (v : Germ M.U (M.Step s)) →
        ∀ᶠ i in M.U, F.Realizes (fun a u => cone u ≤ b a i) (v i) := by
  induction F with
  | leaf q a =>
    let p : M.Square ⊤ := ⟨r,q,eq⟩
    refine ⟨Marks.Front.leaf (M := M.marks) (i := ⊤) p ((M.germ M.Star).lift (b a)),
      h eq,fun v ok => ?_⟩
    have l : ∀ᶠ i in M.U, v i ≤ M.replace p i :=
      Germ.coe_le.mp (show (v : Germ M.U M.Star) ≤ M.mark p from ok.1)
    have val := ((M.germ M.Star).read (v : Germ M.U M.Star) (b a)).mp ok.2
    have e := Germ.coe_eq.mp (M.germ_row (v : Germ M.U M.Star))
    filter_upwards [l,val,e] with i hi vi ei
    rw [ei] at vi
    exact ⟨hi.trans (M.replace_le p i),vi⟩
  | @split s t q l n y cut sub ih =>
    have common (a) : r.base = (y a : M.Step t).base := eq.trans (congrArg Family.base (cut a).symm)
    choose G ready realize using fun a => ih a (common a) (h a)
    let p : M.Square s := ⟨r,q,eq⟩
    let w (a) : M.Square t := ⟨r,y a,common a⟩
    refine ⟨Marks.Front.split (M := M.marks) l w (p := p)
      (fun a => Sync.ext rfl (cut a)) G,ready,fun v ok => ?_⟩
    have le : ∀ᶠ i in M.U, v i ≤ M.replace p i :=
      Germ.coe_le.mp (show (v : Germ M.U (M.Step s)) ≤ M.mark p from ok.1)
    have each (a) : ∀ᶠ i in M.U, ∃ z : M.Step t, z.cut s = v i ∧
        (sub a).Realizes (fun c u => cone u ≤ b c i) z := by
      obtain ⟨z,k,hz⟩ := ok.2 a
      obtain ⟨f,rfl⟩ := M.representatives (Q := M.Step t) z
      have eq' : ∀ᶠ i in M.U, (f i).cut s = v i := Germ.coe_eq.mp k
      exact (eq'.and (realize a f hz)).mono fun i u => ⟨_,u⟩
    exact (le.and (M.all_countable each)).mono fun i u => ⟨u.1.trans (M.replace_le p i),u.2⟩

theorem transfer (F : Shape M.Steps ⊤ L s q) (b : L → Stage κ → M.C)
    (r : M.Star) (eq : r.base = (q : M.Step s).base)
    (h : F.Leaves (fun a (u : M.Star) => ∀ e : r.base = u.base,
      cone (⟨r,u,e⟩ : M.Square ⊤) ≤ M.second (b a))) :
    cone r ≤ M.H (fun i => certified (M.Realizable F b i)) := by
  obtain ⟨G,ready,realize⟩ := M.convert F b r eq h
  apply cone_le_of_dense
  intro t l
  have below : M.start t ≤ M.mark ((⟨r,q,eq⟩ : M.Square s).cut ⊥) := by
    rw [M.initial_mark,M.start_order]
    exact l
  obtain ⟨z,k,hz⟩ := G.simultaneous M.tower M.base_projection
    (M.upper_exact M.Steps (Family.exactCut _ _)) bot_le ready (M.start t) below
  obtain ⟨v,rfl⟩ := M.representatives (Q := M.Step s) z
  have le : ∀ᶠ i in M.U, (v i).base ≤ M.sample t i := by
    have l' : ∀ᶠ i in M.U, (v i).cut ⊥ ≤ (Family.pair (M.sample t i) ⊤ : M.Step ⊥) :=
      Germ.coe_le.mp k
    exact l'.mono fun i a => Family.base_mono a
  obtain ⟨x,ex⟩ := M.every fun i => (v i).base
  refine ⟨x,M.order.mpr ((ex.and le).mono fun i a => a.1.le.trans a.2),
    (M.read _ _).mpr ?_⟩
  exact (ex.and (realize v hz)).mono fun i a =>
    certify (D := M.Realizable F b i) ⟨v i,a.1.symm,a.2⟩

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
