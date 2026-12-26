import DiamondRecursion
import MorassLayerIndex
import MorassGraphCollapse

/-! # The least missed pair commutes with condensation

Elementarity on a transitive set T inside a visible layer suffices
for the bounded failure test. The order used to compare candidate
pairs is the order of the surrounding hierarchy. A competitor below
the collapsed pair lifts to a competitor in T by initiality.

The relation on the collapsed history agrees literally with the old
one below the cut, including its row values.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Diamond
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

open YesMetaZFC.SetTheory.Internal

/-- A bounded piece large enough to read the sequence and every
candidate preceding p. -/
structure Window (Z : M.Models ZF) (ω U L X γ V N Y Q R j T B κ i S H D F : M.Domain) : Prop where
  slice : VisibleLayer Z ω U X γ V N Y
  chart : Chart Z ω U L X Q R j
  access : Access Z U L X 8
  tt : M.TransitiveSet T
  tv : M.mem T V
  tb : Rd_entry_d T B j
  kt : M.mem κ T
  st : M.mem S T
  dt : M.mem D T
  ki : Rd_entry_d κ i j
  sh : Rd_entry_d S H j
  df : Rd_entry_d D F j
  fix : FixedBy_d j i

namespace Window

variable (ctx : Window Z ω U L X γ V N Y Q R j T B κ i S H D F)
include ctx

theoremₛ test (pt : M.mem p T) (pq : Rd_entry_d p q j) :
    Bad_d κ S D p ↔ Bad_d i H F q := by
  have c := ctx.chart
  let ht : Nonempty {x // M.mem x T} := ⟨⟨κ,ctx.kt⟩⟩
  let hb : Nonempty {x // M.mem x B} := ⟨⟨i,(c.mem ctx.ki ctx.tb).mp ctx.kt⟩⟩
  have tr := Transitions.transitive_image c.iso c.vt ctx.tb ctx.tt
  let ρ : Env (rt_model_l T ht) 4 :=
    (⟨fun _ => ⟨p,pt⟩,fun _ => ⟨p,pt⟩⟩ : Env (rt_model_l T ht) 1)
      |>.push ⟨D,ctx.dt⟩ |>.push ⟨S,ctx.st⟩ |>.push ⟨κ,ctx.kt⟩
  let η : Env (rt_model_l B hb) 4 :=
    (⟨fun _ => ⟨q,(c.mem pq ctx.tb).mp pt⟩,fun _ => ⟨i,(c.mem ctx.ki ctx.tb).mp ctx.kt⟩⟩ :
      Env (rt_model_l B hb) 1) |>.push ⟨F,(c.mem ctx.df ctx.tb).mp ctx.dt⟩
      |>.push ⟨H,(c.mem ctx.sh ctx.tb).mp ctx.st⟩ |>.push ⟨i,(c.mem ctx.ki ctx.tb).mp ctx.kt⟩
  let φ : Formula 1 4 := badDiamond_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := by apply badDiamond_m_freeClosed <;> rfl
  have delta : φ.IsDelta0 := bad_delta ..
  have hit : ∀ a, Rd_entry_d (ρ.bound a).val (η.bound a).val j :=
    Fin.cases ctx.ki (Fin.cases ctx.sh (Fin.cases ctx.df (fun _ => pq)))
  have lhs : Formula.satisfies ρ φ ↔ Bad_d κ S D p :=
    (rt_model_delta_l ctx.tt ht delta ρ).trans
      (badDiamond_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  have rhs : Formula.satisfies η φ ↔ Bad_d i H F q :=
    (rt_model_delta_l tr hb delta η).trans
      (badDiamond_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  exact lhs.symm.trans ((ctx.slice.elementary c.iso c.vt ctx.tb ctx.tv ctx.tt ht hb φ closed ρ η hit).trans rhs)

theoremₛ row_in_hull (fn : Fn0_d κ P D) (aκ : M.mem a κ)
    (ax : M.mem a X) (e : Rd_entry_d a y D) : M.mem y X := by
  have c := ctx.chart
  let ht : Nonempty {x // M.mem x T} := ⟨⟨κ,ctx.kt⟩⟩
  let ρ : Env (rt_model_l T ht) 2 :=
    (⟨fun _ => ⟨D,ctx.dt⟩,fun _ => ⟨D,ctx.dt⟩⟩ : Env (rt_model_l T ht) 1)
      |>.push ⟨a,ctx.tt _ ctx.kt _ aκ⟩
  let φ : UnarySchema 2 := {code := closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have read (z : (rt_model_l T ht).Domain) : φ.denote ρ z ↔ Rd_entry_d a z.val D :=
    (UnarySchema.read_open (rd_entry0_m (.bound 1) .newest (.bound 2)) φ.code.closed ρ z).trans
      ((rt_model_delta_l ctx.tt ht (rd_entry0_delta_l (.bound 1) .newest (.bound 2)) (ρ.push z)).trans
        (rd_entry0_sat_l Z.1 _ (.bound 1) .newest (.bound 2)))
  have ty := (rd_entry_transitive_l ctx.tt ctx.dt e).2
  obtain ⟨z,zx,r⟩ := ctx.slice.choose ((ctx.slice.cut _).mpr ⟨c.src ctx.tb,ctx.tv⟩) ctx.tt ht φ ρ
    (Fin.cases ax (fun _ => c.src ctx.df)) ⟨⟨y,ty⟩,(read _).mpr e⟩
  exact Transitions.value_unique fn ((read _).mp r) e ▸ zx

theoremₛ fixed_subset (e : Rd_entry_d y z j) (sub : M.MemberSubset y i) : y = z := by
  have c := ctx.chart
  apply Z.1.eq_of_same_members
  intro a
  constructor
  · exact fun ay => (c.mem (ctx.fix _ (sub _ ay)) e).mp ay
  intro az
  obtain ⟨b,by',m⟩ := c.pre e az
  exact c.val (ctx.fix _ (sub _ by')) m ▸ by'

theoremₛ history (d : Run κ S P D A W) (o : M.IsOrdinal i)
    (ai : M.mem a i) (y : M.Domain) : Rd_entry_d a y D ↔ Rd_entry_d a y F := by
  have c := ctx.chart
  have aa := ctx.fix _ ai
  have ak := (c.mem aa ctx.ki).mpr ai
  have fixed z (e : Rd_entry_d a z D) (t) (m : Rd_entry_d z t j) : z = t :=
    ctx.fixed_subset m (fun b bz => o.transitive _ ai _ (d.sub _ _ e _ bz))
  constructor
  · intro e
    obtain ⟨z,m⟩ := c.map (ctx.row_in_hull d.fn ak (c.src aa) e)
    obtain rfl := fixed _ e _ m
    exact (c.entry ctx.access (by decide) ctx.df aa m).mp e
  intro e
  have yq := (rd_entry_transitive_l c.vt (c.tar ctx.df) e).2
  obtain ⟨z,m⟩ := c.back yq
  have b := (c.entry ctx.access (by decide) ctx.df aa m).mpr e
  exact fixed _ b _ m ▸ b

theoremₛ first (d : Run κ S P D A W) (o : M.IsOrdinal i)
    (gr : Grows_d A W U L) (at' : M.MemberSubset A T)
    (h : First_d A W κ S D p) (pq : Rd_entry_d p q j) :
    First_d Q R i S D q := by
  have c := ctx.chart
  have g : First_d Q R i H F q := by
    refine ⟨c.tar pq,(ctx.test (at' _ h.1) pq).mp h.2.1,?_⟩
    intro v vq vq'
    obtain ⟨r,rv⟩ := c.back vq
    have rp := (c.rel _ _ _ _ rv pq).mpr vq'
    have ra := gr.down c.well (c.sub _ (c.src rv)) h.1 rp
    exact mt (ctx.test (at' _ ra) rv).mpr (h.2.2 _ ra ((gr.test ra h.1).mp rp))
  exact g.change (fun _ m => (c.mem (ctx.fix _ m) ctx.sh).symm)
    (fun _ m _ => (ctx.history d o m _).symm)

end Window

end InfinitaryCombinatorics.Jensen.Diamond
