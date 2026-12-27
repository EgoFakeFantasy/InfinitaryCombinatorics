import Formalizations.MeetingMADNegativeInner.NativeAddressCrossing
import Formalizations.MeetingMADNegativeInner.NativeAllReadsActual
import Formalizations.MeetingMADNegativeInner.NativeBlockRecoding

/-! Actual bounded-name localization for the rich-packet forcing.
The union of finitely many parent menus is used at the first
address crossing along an actual branch through any stronger condition. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w A U K D S C R top H T t e b c : M.Domain}

theoremₛ local_identity_function {L m : M.Domain} (lm : M.MemberSubset L m) :
    ∃ E, M.IsSetFunctionFromTo pairs E L m ∧ ∀ v, M.mem v L → Entry_d M v v E := by
  obtainₛ E,idE,idLaw := ⟪v ∈ L ↦ z ∈ m | z=v⟫ using pairs
  case bound => exact fun v z hv h => h.symm ▸ lm v hv
  exact ⟨E,idE,fun v hv => (idLaw v v).mpr ⟨hv,rfl⟩⟩

theoremₛ packet_localize_from_reads (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (tree : BudgetTree_d pairs w A U K D S T t)
    (addr : M.IsSetInjectionFromTo pairs e S w)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tab : Bounding.Table M w C R H) (valid : Narrow.Valid M b H)
    (bf : Narrow.Positive_d pairs w b)
    (cost : Narrow.Positive_d pairs w c)
    (costLaw : ∀ i k, Entry_d M i k c → MenuCost_d pairs w i k)
    (reads : AllNodeReads_d M w C R H T t e) :
    ∃ Q, M.mem Q C ∧ M.MemberSubset Q T ∧
      ∀ i k m, Entry_d M i k c → Entry_d M i m b →
        ∃ p, Narrow.Possible_d pairs C R H Q i k m p := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨Q,X,P₁,P₂,F,G,hQ,sub,xlaw,ff,gf,menus,rows⟩ :=
    local_row_menus_prune Z hw uf free select space arity tree addr.1 tab valid bf reads pow
  have qc : M.mem Q C := (pos.2.1 Q).mpr ⟨hQ.1.1,t,hQ⟩
  obtain_dep ⟨j₀,hj₀,tj₀⟩ := addr.1.2.2 t (tree.1.1 t tree.2.1)
  have menuWidths x J (xJ : Entry_d M x J G) :
      M.IsSetFunctionFromTo pairs J w P ∧ ExpMenus_d pairs w J := by
    obtain_dep ⟨V,_,xV⟩ := ff.2.2 x (gf.input_mem_of_pairMember xJ)
    exact ⟨(menus x V J xV xJ).2.1,(menus x V J xV xJ).2.2.1⟩
  refine ⟨Q,qc,sub,?_⟩
  intro i k m ik im
  have hi := bf.1.input_mem_of_pairMember im
  have cv := costLaw i k ik
  by_cases small : M.mem j₀ i
  · obtain_dep ⟨L,lm,lc,hit⟩ := early_menu_union_bound Z hw addr gf pow hi cv menuWidths
    obtain_dep ⟨E,idE,idLaw⟩ := local_identity_function Z lm
    refine Narrow.candidates Z (bf.2 i m im) lc idE ?_
    intro p hp pq
    have pQ := ((pos.2.2.2.1 p Q).mp pq).2.2
    obtain_dep ⟨s,hpTree⟩ := ((pos.2.1 p).mp hp).2
    have tp := packet_trunk_le Z hw free space hQ hpTree pQ
    have tS := hQ.1.1 t hQ.2.1
    have tp' : M.mem t p := hpTree.1.2 s hpTree.2.1 t tS tp
    obtain_dep ⟨g,bg,_⟩ := packet_ground_branch_through Z hw free space hpTree tp'
    have bgQ : PacketBranch_d pairs w D Q g := ⟨bg.1,fun n hn => by
      obtain_dep ⟨x,hx,xr⟩ := bg.2 n hn
      exact ⟨x,pQ x hx,xr⟩⟩
    obtain_dep ⟨l,hl,tl⟩ := native_trunk_on_branch Z hw space hQ bgQ
    obtain_dep ⟨x,y,a,j,n,xp,yp,tx,ext,xj,ji,yn,ni⟩ :=
      branch_address_crossing Z hw space hpTree.1 bg addr tp' tl hl hi tj₀ small
    have xq := pQ x xp
    have yq := pQ y yp
    have xt := sub x xq
    have yt := sub y yq
    have xX := (xlaw x).mpr ⟨xt,tx⟩
    obtain_dep ⟨V,xV,row⟩ := rows x xq tx
    obtain_dep ⟨J,_,xJ⟩ := gf.2.2 x xX
    obtain_dep ⟨l',m',en⟩ := ext
    obtain_dep ⟨q',_,fy⟩ := (space y).mp (hQ.1.1 y yq)
    have ad := fy.output_mem_of_pairMember en.last_value
    have aV := (row a).mpr ⟨ad,y,yq,l',m',en⟩
    obtain_dep ⟨W,_,iW⟩ := (menuWidths x J xJ).1.2.2 i hi
    have nw := addr.1.output_mem_of_pairMember yn
    have near : M.mem i n ∨ i=n := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi nw with eq | lt | gt
      · exact Or.inr eq
      · exact Or.inl lt
      · exact (ni gt).elim
    obtain_dep ⟨v,vW,V₀,vC,cone,dec⟩ := (menus x V J xV xJ).2.2.2 a aV i W iW y yt ⟨l',m',en⟩ n yn near
    obtain_dep ⟨r,v',hrTree,hrSub,sy,comp⟩ := packet_cone_at Z hw space hpTree yp
    have rc : M.mem r C := (pos.2.1 r).mpr ⟨hrTree.1.1,v',hrTree⟩
    have rp : Entry_d M r p R := (pos.2.2.2.1 r p).mpr ⟨rc,hp,hrSub⟩
    have rV : Entry_d M r V₀ R := (pos.2.2.2.1 r V₀).mpr
      ⟨rc,vC,fun z hz => (cone z).mpr ⟨sub z (pQ z (hrSub z hz)),comp z hz⟩⟩
    obtain_dep ⟨q,hq,qr,mark⟩ := dec r rc rV
    have vm := valid q i v mark m im
    have vL := hit x j J W v xX xj ji xJ iW vW vm
    exact ⟨q,hq,tab.trans q r p hq rc hp qr rp,v,v,idLaw v vL,mark⟩
  · have near : M.mem i j₀ ∨ i=j₀ := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi hj₀ with eq | lt | gt
      · exact Or.inr eq
      · exact Or.inl lt
      · exact (small gt).elim
    obtain_dep ⟨V,hV,cone,read⟩ := reads t tree.2.1 (fun _ h => h) j₀ hj₀ tj₀
    obtain_dep ⟨v,hv,dec⟩ := read i near
    obtain_dep ⟨q,hq,qV,mark⟩ := dec V hV (tab.refl V hV)
    have vm := valid q i v mark m im
    obtain_dep ⟨E,ef,constant⟩ := ZF.exists_constantFunction zf pairs (source := k) vm
    refine ⟨E,ef,?_⟩
    intro p hp pq
    have pQ := ((pos.2.2.2.1 p Q).mp pq).2.2
    have pV : Entry_d M p V R := (pos.2.2.2.1 p V).mpr ⟨hp,hV,fun x hx =>
      (cone x).mpr ⟨sub x (pQ x hx),(tree.2.2.1 x (sub x (pQ x hx))).2⟩⟩
    obtain_dep ⟨r,hr,rp,mark'⟩ := dec p hp pV
    obtain_dep ⟨j,hj⟩ := cost.2 i k ik
    exact ⟨r,hr,rp,j,v,((constant j v).mpr ⟨hj,rfl⟩),mark'⟩

/-- This supplies the actual fixed-width receiver, not a tree-name
or pure-order hypothesis. The arbitrary-width receiver follows by
native finite-prefix block recoding. -/
theoremₛ packet_fixed_width_capture (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (space : Fseq_space_d pairs w D S)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (addr : M.IsSetInjectionFromTo pairs e S w)
    (pos : PacketPoset_d pairs w A U K D S C R top) :
    ∃ c, Narrow.Positive_d pairs w c ∧ NativeFixedWidthCapture pairs w c C R := by
  obtain_dep ⟨c,cost,costLaw⟩ := menu_cost_exists Z hw
  refine ⟨c,cost,?_⟩
  intro b bf H tab valid p pc
  obtain_dep ⟨t,pt⟩ := ((pos.2.1 p).mp pc).2
  obtain_dep ⟨T,hT,tree,sub,reads⟩ := native_all_node_reads_actual Z hw space free
    (raw_hom_finite_of_selective Z hw uf free select) arity pos tab valid bf addr.1 pc pt
  obtain_dep ⟨Q,hQ,Qsub,hit⟩ := packet_localize_from_reads Z hw uf free select space arity tree addr pos tab valid bf cost costLaw reads
  exact ⟨Q,hQ,(pos.2.2.2.1 Q p).mpr ⟨hQ,pc,fun x hx => sub x (Qsub x hx)⟩,hit⟩

#print axioms packet_localize_from_reads
#print axioms packet_fixed_width_capture
end Formalizations.MeetingMADNegativeInner
