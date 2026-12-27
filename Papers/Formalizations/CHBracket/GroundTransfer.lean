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

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

variable {L : Type} {s : WithTop M.Later} {q : M.Steps.P s}

def Realizable (F : Shape M.Steps ⊤ L s q) (b : L → Stage κ → M.C)
    (i : Stage κ) (p : P κ) : Prop :=
  ∃ v : M.Step s, v.base = p ∧ F.Realizes (fun a u => cone u ≤ b a i) v

def CodedEvent [M.Prepared] (v : Stage κ → M.C) : Prop :=
  ∃ b : Stage κ → Stage κ → B κ, M.Grid b ∧ v = fun i => M.H (b i)

variable [M.Prepared] [M.Basic] [M.Replacements] [M.Levels]

theorem convert (F : Shape M.Steps ⊤ L s q) (b : L → Stage κ → M.C)
    (good : ∀ a, M.CodedEvent (b a)) (r : M.Star) (eq : r.base = (q : M.Step s).base)
    (h : F.Leaves (fun a (u : M.Star) => ∀ e : r.base = u.base,
      cone (⟨r,u,e⟩ : M.Square ⊤) ≤ M.second (b a))) :
    ∃ G : M.marks.Front s (⟨r,q,eq⟩ : M.Square s), G.Ready M.tower ∧
      ∀ v : M.UStage s, G.Realizes v →
        ∀ᶠ i in M.U, F.Realizes (fun a u => cone u ≤ b a i) (v.row i) := by
  induction F with
  | leaf q a =>
    let p : M.Square ⊤ := ⟨r,q,eq⟩
    refine ⟨Marks.Front.leaf (M := M.marks) (i := ⊤) p (M.upperTable.lift (b a)),
      h eq,fun v ok => ?_⟩
    have l : ∀ᶠ i in M.U, v.row i ≤ M.replace p i := ok.1
    have val : ∀ᶠ i in M.U, cone (v.row i) ≤ b a i := by
      have test : cone v ≤ M.upperTable.lift (b a) := ok.2
      obtain ⟨u,hg,e⟩ := good a
      rw [e] at test ⊢
      exact (M.grid_read v hg).mp test
    filter_upwards [l,val] with i hi vi
    exact ⟨hi.trans (M.replace_le p i),vi⟩
  | @split s t q l n y cut sub ih =>
    have common (a) : r.base = (y a : M.Step t).base := eq.trans (congrArg Family.base (cut a).symm)
    choose G ready realize using fun a => ih a (common a) (h a)
    let p : M.Square s := ⟨r,q,eq⟩
    let w (a) : M.Square t := ⟨r,y a,common a⟩
    refine ⟨Marks.Front.split (M := M.marks) l w (p := p)
      (fun a => Sync.ext rfl (cut a)) G,ready,fun v ok => ?_⟩
    have le : ∀ᶠ i in M.U, v.row i ≤ M.replace p i := ok.1
    have each (a) : ∀ᶠ i in M.U, ∃ z : M.Step t, z.cut s = v.row i ∧
        (sub a).Realizes (fun c u => cone u ≤ b c i) z := by
      obtain ⟨z,k,hz⟩ := ok.2 a
      have eq' : (M.proj l z).row = v.row := congrArg UStage.row k
      exact (realize a z hz).mono fun i u => ⟨_,congrFun eq' i,u⟩
    exact (le.and (M.all_countable each)).mono fun i u => ⟨u.1.trans (M.replace_le p i),u.2⟩

theorem transfer (F : Shape M.Steps ⊤ L s q) (b : L → Stage κ → M.C)
    (good : ∀ a, M.CodedEvent (b a)) (r : M.Star) (eq : r.base = (q : M.Step s).base)
    (h : F.Leaves (fun a (u : M.Star) => ∀ e : r.base = u.base,
      cone (⟨r,u,e⟩ : M.Square ⊤) ≤ M.second (b a))) :
    cone r ≤ M.H (fun i => certified (M.Realizable F b i)) := by
  obtain ⟨G,ready,realize⟩ := M.convert F b good r eq h
  apply cone_le_of_dense
  intro t l
  have below : M.start t ≤ M.mark ((⟨r,q,eq⟩ : M.Square s).cut ⊥) := by
    rw [M.initial_mark,M.start_order]
    exact l
  obtain ⟨z,k,hz⟩ := G.simultaneous M.tower M.base_projection
    M.upper_exact bot_le ready (M.start t) below
  let v : M.UStage s := z
  have le : ∀ᶠ i in M.U, (v.row i).base ≤ M.sample t i := by
    have l' : ∀ᶠ i in M.U, (v.row i).cut ⊥ ≤ M.replace (Sync.initial t) i := k
    exact (l'.and (M.replace_base (Sync.initial t))).mono fun _ e =>
      (Family.base_mono e.1).trans_eq e.2
  obtain ⟨x,ex⟩ := M.every _ v.coded.base
  refine ⟨x,M.order.mpr ((ex.and le).mono fun _ a => a.1.le.trans a.2),
    M.write ?_⟩
  exact (ex.and (realize v hz)).mono fun i a =>
    certify (D := M.Realizable F b i) ⟨v.row i,a.1.symm,a.2⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
