import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123264

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Table := Fin 64 → Bool
private def zeroTable : Table := fun _ => false
private def primary (i : Fin 6) : Table := fun r => r.val.testBit i.val
private def primaryWires : List Table := List.ofFn primary
private def Source (gs : List Table) (v : Table) : Prop :=
  v = zeroTable ∨ v ∈ primaryWires ∨ v ∈ gs
private def Available (gs : List Table) (v : Table) : Prop :=
  Source gs v ∨ ∃ u, Source gs u ∧ v = fun r => !(u r)
private def AndLog : List Table → Prop
  | [] => True
  | v :: gs => AndLog gs ∧ ∃ a b : Table,
      Available gs a ∧ Available gs b ∧ v = fun r => a r && b r

private lemma availableZero (gs : List Table) : Available gs zeroTable :=
  Or.inl (Or.inl rfl)

private lemma availableNot {gs : List Table} {a : Table} (h : Available gs a) :
    Available gs (fun r => !(a r)) := by
  rcases h with h | ⟨b, hb, rfl⟩
  · exact Or.inr ⟨a, h, rfl⟩
  · have eq : (fun r => !(!b r)) = b := by funext r; simp
    rw [eq]
    exact Or.inl hb

private lemma availableCons {gs : List Table} {a v : Table} (h : Available gs a) :
    Available (v :: gs) a := by
  have extend : ∀ t, Source gs t → Source (v :: gs) t := by
    rintro t (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
  rcases h with h | ⟨b, hb, rfl⟩
  · exact Or.inl (extend _ h)
  · exact Or.inr ⟨b, extend _ hb, rfl⟩

private def readGate (g : Gate) (w : List Table) : Table :=
  fun r => g.op.eval (g.inputs.map fun i => (w.getD i zeroTable) r)

private def binaryCost (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1

private lemma representGate {gs w : List Table} (good : AndLog gs)
    (wires : ∀ i, Available gs (w.getD i zeroTable))
    (g : Gate) (ops : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (arity : g.inputs.length ≤ 2) :
    ∃ next : List Table, AndLog next ∧ next.length ≤ gs.length + binaryCost g ∧
      (∀ v, Available gs v → Available next v) ∧ Available next (readGate g w) := by
  obtain ⟨op, ins⟩ := g
  change op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) at ops
  change ins.length ≤ 2 at arity
  rcases ops with hand | hor | hnot
  · subst op
    cases ins with
    | nil => exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableNot (availableZero gs)⟩
    | cons i tail =>
      cases tail with
      | nil =>
        have eq : readGate ⟨.and, [i]⟩ w = w.getD i zeroTable := by
          funext r
          simp [readGate, GateOp.eval]
        exact ⟨gs, good, by simp [binaryCost], fun _ h => h, eq ▸ wires i⟩
      | cons j tail =>
        cases tail with
        | cons _ _ => simp at arity
        | nil =>
          let v : Table := fun r => (w.getD i zeroTable) r && (w.getD j zeroTable) r
          refine ⟨v :: gs, ⟨good, _, _, wires i, wires j, rfl⟩, by simp [binaryCost],
            fun _ h => availableCons h, ?_⟩
          refine Or.inl (Or.inr (Or.inr (List.mem_cons.mpr (Or.inl ?_))))
          funext r
          simp [v, readGate, GateOp.eval]
  · subst op
    cases ins with
    | nil => exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableZero gs⟩
    | cons i tail =>
      cases tail with
      | nil =>
        have eq : readGate ⟨.or, [i]⟩ w = w.getD i zeroTable := by
          funext r
          simp [readGate, GateOp.eval]
        exact ⟨gs, good, by simp [binaryCost], fun _ h => h, eq ▸ wires i⟩
      | cons j tail =>
        cases tail with
        | cons _ _ => simp at arity
        | nil =>
          let v : Table := fun r => !(w.getD i zeroTable r) && !(w.getD j zeroTable r)
          refine ⟨v :: gs, ⟨good, _, _, availableNot (wires i), availableNot (wires j), rfl⟩,
            by simp [binaryCost], fun _ h => availableCons h, ?_⟩
          refine Or.inr ⟨v, Or.inr (Or.inr (by simp)), ?_⟩
          funext r
          simp [v, readGate, GateOp.eval]
  · subst op
    cases ins with
    | nil => exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableNot (availableZero gs)⟩
    | cons i _ =>
      exact ⟨gs, good, by simp [binaryCost], fun _ h => h, availableNot (wires i)⟩

private lemma availableRead {gs w : List Table} (h : ∀ v ∈ w, Available gs v) (i : ℕ) :
    Available gs (w.getD i zeroTable) := by
  by_cases hi : i < w.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      h w[i] (List.getElem_mem hi)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ i)] using
      availableZero gs

private def extendWires (w : List Table) (g : Gate) : List Table := w ++ [readGate g w]

private lemma representGates (gates : List Gate) (w gs : List Table) (good : AndLog gs)
    (wires : ∀ v ∈ w, Available gs v)
    (fan : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ next : List Table, AndLog next ∧ next.length ≤ gs.length + (gates.map binaryCost).sum ∧
      ∀ v ∈ gates.foldl extendWires w, Available next v := by
  induction gates generalizing gs w with
  | nil => exact ⟨gs, good, by simp, wires⟩
  | cons g tail ih =>
    obtain ⟨op, len⟩ := fan g (by simp)
    obtain ⟨mid, hmid, bound, keep, newWire⟩ := representGate good (availableRead wires) g op len
    have memMid : ∀ v ∈ extendWires w g, Available mid v := by
      intro v hv
      simp only [extendWires, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact keep _ (wires v hv)
      · exact newWire
    obtain ⟨next, valid, size, mem⟩ := ih (extendWires w g) mid hmid memMid
      (fun h hh => fan h (List.mem_cons_of_mem _ hh))
    refine ⟨next, valid, ?_, mem⟩
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma binaryCostBound (gates : List Gate) : (gates.map binaryCost).sum ≤ gates.length := by
  induction gates with
  | nil => simp
  | cons g t ih =>
    have h : binaryCost g ≤ 1 := by
      unfold binaryCost
      split <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma costWhenNot (gates : List Gate) (h : ∃ g ∈ gates, g.op = GateOp.not) :
    (gates.map binaryCost).sum < gates.length := by
  induction gates with
  | nil => simp at h
  | cons g t ih =>
    obtain ⟨a, ha, hop⟩ := h
    rcases List.mem_cons.mp ha with rfl | hin
    · have hzero : binaryCost a = 0 := by simp [binaryCost, hop]
      simpa [hzero] using Nat.lt_succ_of_le (binaryCostBound t)
    · have hcost : binaryCost g ≤ 1 := by unfold binaryCost; split <;> decide
      have ht := ih ⟨a, hin, hop⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

private lemma mapRead (w : List Table) (i : ℕ) (r : Fin 64) :
    ((w.map fun v => v r).getD i false) = (w.getD i zeroTable) r := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> rfl

private lemma mapFold (gates : List Gate) (w : List Table) (r : Fin 64) :
    ((gates.foldl extendWires w).map fun v => v r) =
      gates.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)])
        (w.map fun v => v r) := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, extendWires, List.map_append, List.map_cons, List.map_nil,
      readGate, mapRead]

private lemma representCircuit (C : Circuit) (fan : FanInTwo C)
    (hnot : ∃ g ∈ C.gates, g.op = GateOp.not) :
    ∃ gs : List Table, AndLog gs ∧ gs.length < C.size ∧
      Available gs (fun r => C.eval (List.ofFn fun i => primary i r)) := by
  obtain ⟨gs, valid, bound, wires⟩ := representGates C.gates primaryWires [] trivial
    (fun v hv => Or.inl (Or.inr (Or.inl hv))) fan
  have size := costWhenNot C.gates hnot
  simp only [List.length_nil, Nat.zero_add] at bound
  refine ⟨gs, valid, lt_of_le_of_lt bound size, ?_⟩
  have output := availableRead wires C.output
  convert output using 1
  funext r
  rw [← mapRead, mapFold]
  simp [Circuit.eval, Circuit.wires, primaryWires]

private abbrev Lit := ℕ × Bool
private abbrev Node := Lit × Lit

private def signed (p : Bool) (v : Table) : Table := fun r => xor (v r) p

private lemma signedFalse (v : Table) : signed false v = v := by
  funext r
  simp [signed]

private lemma signedFlip (v : Table) (p : Bool) :
    (fun r => !(signed p v r)) = signed (!p) v := by
  funext r
  cases p <;> cases v r <;> simp_all [signed, Bool.xor]

private def litVal (w : List Table) (a : Lit) : Table := signed a.2 (w.getD a.1 zeroTable)
private def netStep (w : List Table) (g : Node) : List Table :=
  w ++ [fun r => litVal w g.1 r && litVal w g.2 r]
private def runNet (P : List Node) : List Table := P.foldl netStep primaryWires
private def ValidNet (P : List Node) : Prop :=
  ∀ i (hi : i < P.length), P[i].1.1 < P[i].2.1 ∧ P[i].2.1 < 6 + i
private def Encodes (P : List Node) (v : Table) : Prop :=
  (∃ b : Bool, v = fun _ => b) ∨ ∃ a : Lit, a.1 < (runNet P).length ∧ v = litVal (runNet P) a

private lemma lengthRun (P : List Node) : (runNet P).length = 6 + P.length := by
  have aux (G : List Node) (w : List Table) :
      (G.foldl netStep w).length = w.length + G.length := by
    induction G generalizing w with
    | nil => simp
    | cons g G ih =>
      simp only [List.foldl_cons, ih, netStep, List.length_append, List.length_nil,
        List.length_cons]
      omega
  simpa [runNet, primaryWires] using aux P primaryWires

private lemma encodesNeg {P : List Node} {v : Table} (h : Encodes P v) :
    Encodes P (fun r => !(v r)) := by
  rcases h with ⟨b, rfl⟩ | ⟨⟨i,p⟩, hi, rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨(i,!p), hi, signedFlip _ _⟩

private lemma encodesConstant (P : List Node) (b : Bool) : Encodes P (fun _ => b) :=
  Or.inl ⟨b,rfl⟩

private lemma netAppend (P : List Node) (g : Node) :
    runNet (P ++ [g]) = netStep (runNet P) g := by simp [runNet]

private lemma validAppend (P : List Node) (g : Node) (valid : ValidNet P)
    (ordered : g.1.1 < g.2.1) (limit : g.2.1 < (runNet P).length) : ValidNet (P ++ [g]) := by
  intro i hi
  by_cases h : i < P.length
  · simpa [List.getElem_append_left h] using valid i h
  · have eq : i = P.length := by simp at hi; omega
    subst i
    simpa [List.getElem_append_right, lengthRun] using And.intro ordered limit

private lemma encodesWeaken {P : List Node} {v : Table} (h : Encodes P v) (g : Node) :
    Encodes (P ++ [g]) v := by
  rcases h with h | ⟨⟨i,p⟩, hi, eq⟩
  · exact Or.inl h
  · refine Or.inr ⟨(i,p), ?_, ?_⟩
    · simp only [netAppend, netStep, List.length_append, List.length_singleton]
      omega
    · rw [eq, netAppend]
      simp [litVal, netStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma representOrdered {P : List Node} {a b : Lit} (valid : ValidNet P)
    (ordered : a.1 < b.1) (limit : b.1 < (runNet P).length) :
    ∃ Q : List Node, ValidNet Q ∧ Q.length ≤ P.length + 1 ∧
      (∀ v, Encodes P v → Encodes Q v) ∧
      Encodes Q (fun r => litVal (runNet P) a r && litVal (runNet P) b r) := by
  let g : Node := (a,b)
  refine ⟨P ++ [g], validAppend P g valid ordered limit, by simp, fun _ h => encodesWeaken h g,
    Or.inr ⟨((runNet P).length,false), ?_, ?_⟩⟩
  · simp [netAppend, netStep]
  · rw [netAppend]
    simp [litVal, signedFalse, netStep, List.getD_eq_getElem?_getD, g]

private lemma representAnd {P : List Node} {a b : Table} (valid : ValidNet P)
    (ha : Encodes P a) (hb : Encodes P b) :
    ∃ Q : List Node, ValidNet Q ∧ Q.length ≤ P.length + 1 ∧
      (∀ v, Encodes P v → Encodes Q v) ∧ Encodes Q (fun r => a r && b r) := by
  have base {v : Table} (hv : Encodes P v) :
      ∃ Q : List Node, ValidNet Q ∧ Q.length ≤ P.length + 1 ∧
        (∀ u, Encodes P u → Encodes Q u) ∧ Encodes Q v :=
    ⟨P,valid,by omega,fun _ h => h,hv⟩
  rcases ha with ⟨c,rfl⟩ | ⟨⟨i,p⟩, hi, rfl⟩
  · cases c
    · exact base (encodesConstant P false)
    · simpa using base hb
  · rcases hb with ⟨c,rfl⟩ | ⟨⟨j,q⟩, hj, rfl⟩
    · cases c
      · simpa using base (encodesConstant P false)
      · simpa using base (Or.inr ⟨(i,p),hi,rfl⟩ : Encodes P _)
    · change i < (runNet P).length at hi
      change j < (runNet P).length at hj
      rcases lt_trichotomy i j with lt | eq | gt
      · exact representOrdered (a := (i,p)) (b := (j,q)) valid lt hj
      · subst j
        by_cases same : p = q
        · subst q
          simpa using base (Or.inr ⟨(i,p),hi,rfl⟩ : Encodes P _)
        · have eq : (fun r => litVal (runNet P) (i,p) r && litVal (runNet P) (i,q) r) =
              (fun _ => false) := by
            funext r
            cases p <;> cases q <;> simp_all [litVal, signed, Bool.xor]
          rw [eq]
          exact base (encodesConstant P false)
      · simpa [Bool.and_comm] using representOrdered (a := (j,q)) (b := (i,p)) valid gt hi

private lemma regularize (gs : List Table) (valid : AndLog gs) :
    ∃ P : List Node, ValidNet P ∧ P.length ≤ gs.length ∧ ∀ v, Available gs v → Encodes P v := by
  have inputs {P : List Node} (a : Table) (h : a ∈ primaryWires) : Encodes P a := by
    have hprefix : ∃ tail, runNet P = primaryWires ++ tail := by
      have aux (G : List Node) (w : List Table) :
          ∃ tail, G.foldl netStep w = w ++ tail := by
        induction G generalizing w with
        | nil => exact ⟨[], by simp⟩
        | cons g gs ih =>
          obtain ⟨t, eq⟩ := ih (netStep w g)
          exact ⟨(fun r => litVal w g.1 r && litVal w g.2 r) :: t, by rw [List.foldl_cons, eq]; simp [netStep, List.append_assoc]⟩
      exact aux P primaryWires
    obtain ⟨t, ht⟩ := hprefix
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
    refine Or.inr ⟨(i,false), by rw [ht]; simp; omega, ?_⟩
    simp [litVal, signedFalse, ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi,eq]
  induction gs with
  | nil =>
    refine ⟨[], by intro i hi; simp at hi, by simp, ?_⟩
    have raw : ∀ v, Source [] v → Encodes [] v := by
      rintro v (rfl | h | h)
      · exact encodesConstant [] false
      · exact inputs _ h
      · simp at h
    rintro v (h | ⟨u,hu,rfl⟩)
    · exact raw _ h
    · exact encodesNeg (raw _ hu)
  | cons g gs ih =>
    obtain ⟨old, a,b,ha,hb,rfl⟩ := valid
    obtain ⟨P,hP,len,enc⟩ := ih old
    obtain ⟨Q,hQ,bound,keep,out⟩ := representAnd hP (enc _ ha) (enc _ hb)
    refine ⟨Q,hQ,by simp; omega, ?_⟩
    have raw : ∀ v, Source ((fun r => a r && b r) :: gs) v → Encodes Q v := by
      rintro v (h | h | h)
      · exact keep _ (enc _ (Or.inl (Or.inl h)))
      · exact keep _ (enc _ (Or.inl (Or.inr (Or.inl h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact out
        · exact keep _ (enc _ (Or.inl (Or.inr (Or.inr h))))
    rintro v (h | ⟨u,hu,rfl⟩)
    · exact raw _ h
    · exact encodesNeg (raw _ hu)

private def target : Table := fun r =>
  Nat.testBit (4007717088 * 2 ^ 32 + 4003506176) r.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private lemma rowIndex : ∀ r : Fin 64,
    (∑ i : Fin 6, if primary i r then 2 ^ (i : ℕ) else 0) = r.val := by
  decide

namespace LmetaNeeded

def needed (b o : Nat) : List (Nat × Nat) → Finset Nat
  | [] => {o}
  | p :: gs =>
    let future := needed (b+1) o gs
    if b ∈ future then insert p.1 (insert p.2 (future.erase b)) else future

def dependencies {α : Type*} (u v : Nat → α) (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: gs =>
    (u p.1 = v p.1 → u p.2 = v p.2 → u b = v b) ∧ dependencies u v (b+1) gs

theorem factor {α : Type*} {u v : Nat → α} (b o : Nat) (gs : List (Nat × Nat))
    (hd : dependencies u v b gs) (h : ∀ x ∈ needed b o gs, u x = v x) :
    u o = v o := by
  induction gs generalizing b with
  | nil => exact h o (by simp [needed])
  | cons p gs ih =>
    obtain ⟨step, hd⟩ := hd
    apply ih (b+1) hd
    intro x hx
    by_cases hb : b ∈ needed (b+1) o gs
    · by_cases he : x = b
      · subst x
        apply step
        · exact h _ (by simp [needed,hb])
        · exact h _ (by simp [needed,hb])
      · exact h x (by simp [needed,hb,he,hx])
    · exact h x (by simpa [needed,hb] using hx)

theorem separates {α : Type*} {u v : Nat → α} (b o : Nat) (gs : List (Nat × Nat))
    (hd : dependencies u v b gs) (h : u o ≠ v o) :
    ∃ x ∈ needed b o gs, u x ≠ v x := by
  by_contra! hn
  exact h (factor b o gs hd hn)

def ordered (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: gs => p.1 < b ∧ p.2 < b ∧ p.1 ≠ p.2 ∧ ordered (b+1) gs

theorem needed_lt (b o : Nat) (gs : List (Nat × Nat)) (ho : ordered b gs)
    (hend : o < b+gs.length) : ∀ x ∈ needed b o gs, x < b := by
  induction gs generalizing b with
  | nil => simpa [needed] using hend
  | cons p gs ih =>
    obtain ⟨ha,hb,_,ho⟩ := ho
    have H := ih (b+1) ho (by simp at hend; omega)
    intro x hx
    by_cases hn : b ∈ needed (b+1) o gs
    · simp only [needed,hn,ite_true,Finset.mem_insert,Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨hne,hx⟩
      · exact ha
      · exact hb
      · have := H x hx
        omega
    · simp only [needed,hn,ite_false] at hx
      have hne : x ≠ b := fun h => hn (h ▸ hx)
      have := H x hx
      omega

def kept (b o : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | _ :: gs => (if b ∈ needed (b+1) o gs then 1 else 0) + kept (b+1) o gs

def retained (b o : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: gs =>
    let future := needed (b+1) o gs
    (if b ∈ future then (({p.1,p.2} : Finset Nat) ∩ future.erase b).card else 0)
      + retained (b+1) o gs

theorem count (b o : Nat) (gs : List (Nat × Nat)) (ho : ordered b gs) :
    (needed b o gs).card + retained b o gs = 1 + kept b o gs := by
  induction gs generalizing b with
  | nil => simp [needed,retained,kept]
  | cons p gs ih =>
    obtain ⟨ha,hb,hd,ho⟩ := ho
    have h := ih (b+1) ho
    by_cases hn : b ∈ needed (b+1) o gs
    · let f := needed (b+1) o gs
      have he : (f.erase b).card + 1 = f.card := Finset.card_erase_add_one hn
      have hp : ({p.1,p.2} : Finset Nat).card = 2 := by simp [hd]
      have hc := Finset.card_union_add_card_inter ({p.1,p.2} : Finset Nat) (f.erase b)
      have heq : insert p.1 (insert p.2 (f.erase b)) =
          ({p.1,p.2} : Finset Nat) ∪ f.erase b := by ext; simp
      simp only [needed,retained,kept,hn,ite_true]
      change (insert p.1 (insert p.2 (f.erase b))).card + ((({p.1,p.2} : Finset Nat) ∩ f.erase b).card + retained (b+1) o gs) = _
      rw [heq]
      change f.card + retained (b+1) o gs = 1 + kept (b+1) o gs at h
      omega
    · simpa [needed,retained,kept,hn] using h

theorem kept_le (b o : Nat) (gs : List (Nat × Nat)) : kept b o gs ≤ gs.length := by
  induction gs generalizing b with
  | nil => simp [kept]
  | cons p gs ih =>
    have h := ih (b+1)
    simp only [kept,List.length_cons]
    split <;> omega

theorem all_inputs {α : Type*} (b o : Nat) (gs : List (Nat × Nat))
    (ho : ordered b gs) (hend : o < b+gs.length)
    (hess : ∀ i < b, ∃ u v : Nat → α, dependencies u v b gs ∧ u o ≠ v o ∧
      ∀ x < b, u x ≠ v x → x = i) :
    needed b o gs = Finset.range b := by
  ext i
  constructor
  · intro hi
    exact Finset.mem_range.mpr (needed_lt b o gs ho hend i hi)
  · intro hi
    obtain ⟨u,v,hd,hn,hu⟩ := hess i (Finset.mem_range.mp hi)
    obtain ⟨x,hx,hne⟩ := separates b o gs hd hn
    exact hu x (needed_lt b o gs ho hend x hx) hne ▸ hx

theorem dependencies_drop {α : Type*} {u v : Nat → α}
    (n j : Nat) (gs : List (Nat × Nat)) (h : dependencies u v n gs) :
    dependencies u v (n+j) (gs.drop j) := by
  induction j generalizing n gs with
  | zero => simpa using h
  | succ j ih =>
    cases gs with
    | nil => trivial
    | cons p gs =>
      have H := ih (n+1) gs h.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using H

theorem boundary_separates {α : Type*} {u v : Nat → α}
    (n j o : Nat) (gs : List (Nat × Nat)) (h : dependencies u v n gs) (hne : u o ≠ v o) :
    ∃ i ∈ needed (n+j) o (gs.drop j), u i ≠ v i :=
  separates _ _ _ (dependencies_drop n j gs h) hne

end LmetaNeeded

namespace LmetaSearch

open LmetaNeeded

def keep (flag : Bool) (x : Nat) : List Nat := if flag then [x] else []

private theorem decompositions (f : Finset Nat) (b a c : Nat)
    (hb : b ∈ f) (ha : a ≠ b) (hc : c ≠ b) (hd : a ≠ c) :
    let r := ((f.erase b).erase a).erase c
    (insert a (insert c (f.erase b))).toList.Perm (a :: c :: r.toList) ∧
      f.toList.Perm (b :: (keep (decide (a∈f)) a ++ keep (decide (c∈f)) c ++ r.toList)) := by
  dsimp only
  let r := ((f.erase b).erase a).erase c
  have ar : a ∉ r := by simp [r]
  have cr : c ∉ r := by simp [r]
  have br : b ∉ r := by simp [r]
  have dr := r.nodup_toList
  constructor
  · apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simpa [r,hd] using (show (a :: c :: r.toList).Nodup by simp [hd,ar,cr,dr]))).2
    intro i
    simp
    grind
  · change f.toList.Perm (b :: (keep _ a ++ keep _ c ++ r.toList))
    by_cases af : a ∈ f <;> by_cases cf : c ∈ f
    all_goals
      simp only [af,cf,decide_true,decide_false,keep,ite_true,ite_false,Bool.false_eq_true,List.cons_append,List.nil_append]
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [hd,Ne.symm ha,Ne.symm hc,ar,cr,br,dr])).2
      intro i
      simp [r]
      grind

def gateWords (sign : Bool → Nat → Nat) (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: gs => (∃ nx ny, w b = sign nx (w p.1) &&& sign ny (w p.2)) ∧
    gateWords sign w (b+1) gs

def covers (feasible : List Nat → Bool) (w : Nat → Nat) (b o : Nat)
    (gs : List (Nat × Nat)) : Prop :=
  ∀ j ≤ gs.length, ∀ s : List Nat,
    s.Perm ((needed (b+j) o (gs.drop j)).toList.map w) → feasible s = true

theorem accept
    (feasible : List Nat → Bool) (sign : Bool → Nat → Nat)
    (step : Nat → List Nat → (List Nat → Bool) → Bool)
    (search : Nat → Nat → List Nat → Bool)
    (search0 : ∀ left s, search 0 left s = feasible s)
    (searchS : ∀ d left s, search (d+1) left s =
      (feasible s && (s.length == 1 || step left s (search d (left-1)))))
    (stepOK : ∀ {left x y : Nat} {s rest : List Nat} {p : List Nat → Bool}
      (nx ny kx ky : Bool), s.Perm (x :: y :: rest) →
      (keep kx x ++ keep ky y ++ rest).length < left →
      (∀ s', s'.Perm ((sign nx x &&& sign ny y) :: (keep kx x ++ keep ky y ++ rest)) →
        p s' = true) → step left s p = true)
    (w : Nat → Nat) (b o d left : Nat) (gs : List (Nat × Nat)) (s : List Nat)
    (order : ordered b gs) (gates : gateWords sign w b gs) (cov : covers feasible w b o gs)
    (budget : gs.length ≤ left)
    (state : s.Perm ((needed b o gs).toList.map w)) : search d left s = true := by
  induction gs generalizing b d left s with
  | nil =>
    have hf := cov 0 (by simp) s (by simpa using state)
    have hl := state.length_eq
    simp [needed] at hl
    cases d with
    | zero => simpa [search0] using hf
    | succ d => simp [searchS,hf,hl]
  | cons p gs ih =>
    obtain ⟨ha,hc,hd,ord⟩ := order
    obtain ⟨⟨nx,ny,gate⟩,gates⟩ := gates
    have hf := cov 0 (by simp) s (by simpa using state)
    have cov' : covers feasible w (b+1) o gs := by
      intro j hj t ht
      apply cov (j+1) (by simp; omega) t
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
    have bud : gs.length+1 ≤ left := budget
    by_cases hb : b ∈ needed (b+1) o gs
    · cases d with
      | zero => simpa [search0] using hf
      | succ d =>
        rw [searchS,hf]
        simp only [Bool.true_and, Bool.or_eq_true]
        right
        let f := needed (b+1) o gs
        let r := ((f.erase b).erase p.1).erase p.2
        let kx := decide (p.1 ∈ f)
        let ky := decide (p.2 ∈ f)
        obtain ⟨bef,aft⟩ := decompositions f b p.1 p.2 hb (by omega) (by omega) hd
        have hbefore : s.Perm (w p.1 :: w p.2 :: r.toList.map w) := by
          apply state.trans
          simpa [needed,hb,f,r] using bef.map w
        have hafter : (f.toList.map w).Perm
            (w b :: (keep kx (w p.1) ++ keep ky (w p.2) ++ r.toList.map w)) := by
          have hmap (k : Bool) (x : Nat) : (keep k x).map w = keep k (w x) := by cases k <;> simp [keep]
          simpa only [List.map_cons,List.map_append,hmap,kx,ky,r] using aft.map w
        apply stepOK nx ny kx ky hbefore
        · have h := hafter.length_eq
          have h1 := count (b+1) o gs ord
          have h2 := kept_le (b+1) o gs
          simp only [List.length_map,Finset.length_toList,List.length_cons] at h
          change f.card + _ = _ at h1
          omega
        · intro t ht
          rw [← gate] at ht
          exact ih (b+1) d (left-1) t ord gates cov' (by omega) (ht.trans hafter.symm)
    · have hs : s.Perm ((needed (b+1) o gs).toList.map w) := by
        simpa [needed,hb] using state
      exact ih (b+1) d left s ord gates cov' (by omega) hs

end LmetaSearch

namespace Live

def low : Nat := 72057594037927935
def full : Nat := 5192296858534827628530496329220095
def diff (x : Nat) : Nat := (x ^^^ (x >>> 56)) &&& low
def cov (s : List Nat) : Nat := s.foldl (fun a x => a ||| diff x) 0
def feasible (s : List Nat) : Bool := cov s == low
def signed (neg : Bool) (x : Nat) := if neg then full ^^^ x else x
def retained (keep : Bool) (x : Nat) : List Nat := if keep then [x] else []

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: as => (a, as) :: (picks as).map (fun (b, bs) => (b, a :: bs))

def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | a :: as => (picks as).map (fun (b, bs) => (a, b, bs)) ++
      (pairs as).map (fun (x, y, bs) => (x, y, a :: bs))

def outcomes (left a b : Nat) (rest : List Nat) : List (List Nat) :=
  [rest, a :: rest, b :: rest, a :: b :: rest].flatMap (fun t =>
    if t.length < left then
      [a &&& b, signed true a &&& b, a &&& signed true b, signed true a &&& signed true b].map
        (fun w => w :: t)
    else [])

def children (left : Nat) (s : List Nat) : List (List Nat) :=
  (pairs s).flatMap (fun (a, b, rest) => outcomes left a b rest)

def step (left : Nat) (s : List Nat) (p : List Nat → Bool) : Bool :=
  (children left s).any p

def search : Nat → Nat → List Nat → Bool
  | 0, _, s => feasible s
  | n+1, left, s => feasible s && (s.length == 1 || step left s (search n (left-1)))

def start : List Nat := [684697060679162410783410031296511, 899461140101500438985083730147527, 3897817887588616928511775706464248, 4350734080083685360535158132818175, 5100867561098177047301348917247744, 5191643047273063716837825739489280]

lemma search_false_of_infeasible (n left : Nat) (s : List Nat) (h : feasible s = false) :
    search n left s = false := by
  cases n <;> simp [search,h]

lemma search_eq_any (n left : Nat) (s : List Nat) (hs : feasible s = true) (hl : s.length ≠ 1) :
    search (n+1) left s = ((children left s).filter feasible).any (search n (left-1)) := by
  have hlen : (s.length == 1) = false := by simpa using hl
  rw [search]
  simp only [hs, hlen, Bool.false_or, Bool.true_and, step]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ⟨ht, by
      cases hf : feasible t
      · rw [search_false_of_infeasible n (left-1) t hf] at h
        contradiction
      · rfl⟩, h⟩
  · rintro ⟨t, ⟨ht, _⟩, h⟩
    exact ⟨t, ht, h⟩

lemma picks_hit (x : Nat) (pre suf : List Nat) :
    (x, pre ++ suf) ∈ picks (pre ++ x :: suf) := by
  induction pre with
  | nil => simp [picks]
  | cons z pre ih =>
    simp only [List.cons_append, picks, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(x, pre ++ suf), ih, rfl⟩

lemma pairs_hit (a b : Nat) (pre mid suf : List Nat) :
    (a, b, pre ++ (mid ++ suf)) ∈ pairs (pre ++ a :: (mid ++ b :: suf)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, pairs, List.mem_append, List.mem_map]
    exact Or.inl ⟨(b, mid ++ suf), picks_hit b mid suf, rfl⟩
  | cons z pre ih =>
    simp only [List.cons_append, pairs, List.mem_append, List.mem_map]
    exact Or.inr ⟨(a, b, pre ++ (mid ++ suf)), ih, rfl⟩

lemma pairs_perm (a b : Nat) (pre mid suf : List Nat) :
    (pre ++ a :: (mid ++ b :: suf)).Perm (a :: b :: (pre ++ (mid ++ suf))) := by
  apply List.Perm.trans List.perm_middle
  apply List.Perm.cons
  simpa [List.append_assoc] using
    (List.perm_middle (l₁ := pre ++ mid) (l₂ := suf) (a := b))

lemma pairs_cover {s rest : List Nat} {x y : Nat} (hs : s.Perm (x :: y :: rest)) :
    ∃ a b t, (a,b,t) ∈ pairs s ∧ t.Perm rest ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) := by
  have hx : x ∈ s := hs.mem_iff.mpr (by simp)
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hx
  have hr := (List.perm_cons x).mp (List.perm_middle.symm.trans hs)
  have hy : y ∈ pre ++ suf := hr.mem_iff.mpr (by simp)
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨l,m,rfl⟩ := List.mem_iff_append.mp hy
    have hp : (l ++ y :: (m ++ x :: suf)).Perm (x :: y :: rest) := by
      simpa [List.append_assoc] using hs
    have hrest := (List.perm_cons x).mp ((List.perm_cons y).mp
      ((pairs_perm y x l m suf).symm.trans (hp.trans (List.Perm.swap _ _ _))))
    refine ⟨y,x,l ++ (m ++ suf),?_,hrest,Or.inr ⟨rfl,rfl⟩⟩
    simpa [List.append_assoc] using pairs_hit y x l m suf
  · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp hy
    exact ⟨x,y,pre ++ (m ++ r),pairs_hit x y pre m r,
      (List.perm_cons y).mp ((List.perm_cons x).mp ((pairs_perm x y pre m r).symm.trans hs)),
      Or.inl ⟨rfl,rfl⟩⟩

lemma outcome_mem (x y left : Nat) (t : List Nat) (nx ny kx ky : Bool)
    (hlen : (retained kx x ++ retained ky y ++ t).length < left) :
    (signed nx x &&& signed ny y) :: (retained kx x ++ retained ky y ++ t) ∈ outcomes left x y t := by
  apply List.mem_flatMap.mpr
  refine ⟨retained kx x ++ retained ky y ++ t, ?_, ?_⟩
  · cases kx <;> cases ky <;> simp [retained]
  · simp only [if_pos hlen, List.mem_map]
    refine ⟨signed nx x &&& signed ny y, ?_, rfl⟩
    cases nx <;> cases ny <;> simp [signed]

lemma step_accepts {left x y : Nat} {s rest : List Nat} {p : List Nat → Bool}
    (nx ny kx ky : Bool) (hs : s.Perm (x :: y :: rest))
    (hlen : (retained kx x ++ retained ky y ++ rest).length < left)
    (hp : ∀ s', s'.Perm ((signed nx x &&& signed ny y) :: (retained kx x ++ retained ky y ++ rest)) →
      p s' = true) : step left s p = true := by
  obtain ⟨a,b,t,hmem,ht,hord⟩ := pairs_cover hs
  apply List.any_eq_true.mpr
  rcases hord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hperm := ht.append_left (retained kx a ++ retained ky b)
    have hc := outcome_mem a b left t nx ny kx ky (hperm.length_eq ▸ hlen)
    exact ⟨_,List.mem_flatMap.mpr ⟨(a,b,t),hmem,hc⟩,hp _ (hperm.cons _)⟩
  · have hperm : (retained ky a ++ retained kx b ++ t).Perm (retained kx b ++ retained ky a ++ rest) :=
      (List.perm_append_comm.append_right t).trans (ht.append_left _)
    have hc := outcome_mem a b left t ny nx ky kx (hperm.length_eq ▸ hlen)
    refine ⟨_,List.mem_flatMap.mpr ⟨(a,b,t),hmem,hc⟩,hp _ ?_⟩
    rw [Nat.and_comm (signed ny a)]
    exact hperm.cons _

def r0 : List Nat := [654108792991306024284969780656327,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r1 : List Nat := [245352347110194414700113949491200,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r2 : List Nat := [30588267687856386498440250640184,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r3 : List Nat := [4262247450745470803046972348432384,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r4 : List Nat := [157160527776836803989880824,684697060679162410783410031296511,3897817887588616928511775706464248,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r5 : List Nat := [3897817730428089151674971716583424,684697060679162410783410031296511,3897817887588616928511775706464248,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r6 : List Nat := [684696903518634633946606041415687,684697060679162410783410031296511,3897817887588616928511775706464248,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r7 : List Nat := [609782067427576066072114581340160,684697060679162410783410031296511,3897817887588616928511775706464248,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r8 : List Nat := [10147394503204178777784689213695,684697060679162410783410031296511,4350734080083685360535158132818175,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r9 : List Nat := [4340586685580481181757373443604480,684697060679162410783410031296511,4350734080083685360535158132818175,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r10 : List Nat := [674549666175958232005625342082816,684697060679162410783410031296511,4350734080083685360535158132818175,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r11 : List Nat := [167013112275184035989712854319104,684697060679162410783410031296511,4350734080083685360535158132818175,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r12 : List Nat := [674548575724697686715835111046912,684697060679162410783410031296511,5100867561098177047301348917247744,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r13 : List Nat := [4426318985373479360585513806200832,684697060679162410783410031296511,5100867561098177047301348917247744,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r14 : List Nat := [10148484954464724067574920249599,684697060679162410783410031296511,5100867561098177047301348917247744,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r15 : List Nat := [81280812482185857161572491722752,684697060679162410783410031296511,5100867561098177047301348917247744,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r16 : List Nat := [684696903439201602962503149551616,684697060679162410783410031296511,5191643047273063716837825739489280,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r17 : List Nat := [4506946143833862113875322589937664,684697060679162410783410031296511,5191643047273063716837825739489280,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r18 : List Nat := [157239960807820906881744895,684697060679162410783410031296511,5191643047273063716837825739489280,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r19 : List Nat := [653654021803103871763707985920,684697060679162410783410031296511,5191643047273063716837825739489280,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r20 : List Nat := [653807333506810986394351057088,899461140101500438985083730147527,3897817887588616928511775706464248,684697060679162410783410031296511,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r21 : List Nat := [3897164080255110117525381355407160,899461140101500438985083730147527,3897817887588616928511775706464248,684697060679162410783410031296511,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r22 : List Nat := [898807332767993627998689379090439,899461140101500438985083730147527,3897817887588616928511775706464248,684697060679162410783410031296511,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r23 : List Nat := [395671638178217072020031243665408,899461140101500438985083730147527,3897817887588616928511775706464248,684697060679162410783410031296511,4350734080083685360535158132818175,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r24 : List Nat := [81191535728256703100623479767239,899461140101500438985083730147527,4350734080083685360535158132818175,684697060679162410783410031296511,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r25 : List Nat := [4269542544355428657434534653050936,899461140101500438985083730147527,4350734080083685360535158132818175,684697060679162410783410031296511,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r26 : List Nat := [818269604373243735884460250380288,899461140101500438985083730147527,4350734080083685360535158132818175,684697060679162410783410031296511,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r27 : List Nat := [23293174077898532110877946021632,899461140101500438985083730147527,4350734080083685360535158132818175,684697060679162410783410031296511,3897817887588616928511775706464248,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r28 : List Nat := [818268463147117814895604517451776,899461140101500438985083730147527,5100867561098177047301348917247744,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r29 : List Nat := [4282599097951059232405744399795968,899461140101500438985083730147527,5100867561098177047301348917247744,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r30 : List Nat := [81192676954382624089479212695751,899461140101500438985083730147527,5100867561098177047301348917247744,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r31 : List Nat := [10236620482267957139668199276600,899461140101500438985083730147527,5100867561098177047301348917247744,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r32 : List Nat := [898807332663806093345078521102336,899461140101500438985083730147527,5191643047273063716837825739489280,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r33 : List Nat := [4292835714609257623492747218386944,899461140101500438985083730147527,5191643047273063716837825739489280,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r34 : List Nat := [653807437694345640005209045191,899461140101500438985083730147527,5191643047273063716837825739489280,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r35 : List Nat := [3824069566052665380685624,899461140101500438985083730147527,5191643047273063716837825739489280,684697060679162410783410031296511,3897817887588616928511775706464248,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r36 : List Nat := [3894331584286862420092550417219832,3897817887588616928511775706464248,4350734080083685360535158132818175,684697060679162410783410031296511,899461140101500438985083730147527,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r37 : List Nat := [456402495796822940442607715598343,3897817887588616928511775706464248,4350734080083685360535158132818175,684697060679162410783410031296511,899461140101500438985083730147527,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r38 : List Nat := [3486303301754508419225289244416,3897817887588616928511775706464248,4350734080083685360535158132818175,684697060679162410783410031296511,899461140101500438985083730147527,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r39 : List Nat := [838076475149387759576112907157504,3897817887588616928511775706464248,4350734080083685360535158132818175,684697060679162410783410031296511,899461140101500438985083730147527,5100867561098177047301348917247744,5191643047273063716837825739489280]
def r40 : List Nat := [3897708685016916946094148158504704,3897817887588616928511775706464248,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r41 : List Nat := [1203158876081260101207200758743040,3897817887588616928511775706464248,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r42 : List Nat := [109202571699982417627547959544,3897817887588616928511775706464248,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r43 : List Nat := [91320094864950598811519864012807,3897817887588616928511775706464248,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5191643047273063716837825739489280]
def r44 : List Nat := [3897164076477121851368205998620672,3897817887588616928511775706464248,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r45 : List Nat := [653811111495077143569707843576,3897817887588616928511775706464248,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r46 : List Nat := [3897164076477121851368205998620672,3897817887588616928511775706464248,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r47 : List Nat := [1294478970795941865469619740868608,3897817887588616928511775706464248,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r48 : List Nat := [653811111495077143569707843576,3897817887588616928511775706464248,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r49 : List Nat := [150268834549100881887239,3897817887588616928511775706464248,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,4350734080083685360535158132818175,5100867561098177047301348917247744]
def r50 : List Nat := [4259306018169393706358063981641728,4350734080083685360535158132818175,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5191643047273063716837825739489280]
def r51 : List Nat := [841561542928783340943284935606016,4350734080083685360535158132818175,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5191643047273063716837825739489280]
def r52 : List Nat := [91428061914291654177094151176447,4350734080083685360535158132818175,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5191643047273063716837825739489280]
def r53 : List Nat := [1235522358927052053260795904,4350734080083685360535158132818175,5100867561098177047301348917247744,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5191643047273063716837825739489280]
def r54 : List Nat := [4350714271327644055066246186532864,4350734080083685360535158132818175,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744]
def r55 : List Nat := [840928775945419661771579552956416,4350734080083685360535158132818175,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744]
def r56 : List Nat := [19808756041305468911946285311,4350734080083685360535158132818175,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744]
def r57 : List Nat := [634002505722606223758643445504,4350734080083685360535158132818175,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,5100867561098177047301348917247744]
def r58 : List Nat := [5100233733693252540302193273602048,5100867561098177047301348917247744,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175]
def r59 : List Nat := [91409313579811176535632465887232,5100867561098177047301348917247744,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175]
def r60 : List Nat := [633827404924506999155643645696,5100867561098177047301348917247744,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175]
def r61 : List Nat := [19983856839404693514946085119,5100867561098177047301348917247744,5191643047273063716837825739489280,684697060679162410783410031296511,899461140101500438985083730147527,3897817887588616928511775706464248,4350734080083685360535158132818175]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma frontier : (children 8 start).filter feasible = [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass0 : search 4 7 r0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass1 : search 4 7 r1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass2 : search 4 7 r2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass3 : search 4 7 r3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass4 : search 4 7 r4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass5 : search 4 7 r5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass6 : search 4 7 r6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass7 : search 4 7 r7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass8 : search 4 7 r8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass9 : search 4 7 r9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass10 : search 4 7 r10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass11 : search 4 7 r11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass12 : search 4 7 r12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass13 : search 4 7 r13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass14 : search 4 7 r14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass15 : search 4 7 r15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass16 : search 4 7 r16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass17 : search 4 7 r17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass18 : search 4 7 r18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass19 : search 4 7 r19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass20 : search 4 7 r20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass21 : search 4 7 r21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass22 : search 4 7 r22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass23 : search 4 7 r23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass24 : search 4 7 r24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass25 : search 4 7 r25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass26 : search 4 7 r26 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass27 : search 4 7 r27 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass28 : search 4 7 r28 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass29 : search 4 7 r29 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass30 : search 4 7 r30 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass31 : search 4 7 r31 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass32 : search 4 7 r32 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass33 : search 4 7 r33 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass34 : search 4 7 r34 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass35 : search 4 7 r35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass36 : search 4 7 r36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass37 : search 4 7 r37 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass38 : search 4 7 r38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass39 : search 4 7 r39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass40 : search 4 7 r40 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass41 : search 4 7 r41 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass42 : search 4 7 r42 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass43 : search 4 7 r43 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass44 : search 4 7 r44 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass45 : search 4 7 r45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass46 : search 4 7 r46 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass47 : search 4 7 r47 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass48 : search 4 7 r48 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass49 : search 4 7 r49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass50 : search 4 7 r50 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass51 : search 4 7 r51 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass52 : search 4 7 r52 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass53 : search 4 7 r53 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass54 : search 4 7 r54 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass55 : search 4 7 r55 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass56 : search 4 7 r56 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass57 : search 4 7 r57 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass58 : search 4 7 r58 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass59 : search 4 7 r59 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass60 : search 4 7 r60 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma pass61 : search 4 7 r61 = false := by decide +kernel
lemma replay : search 5 8 start = false := by
  rw [search_eq_any 4 8 start (by decide +kernel) (by decide +kernel), frontier, show 8 - 1 = 7 by rfl]
  simp only [List.any_cons, List.any_nil, pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,pass40,pass41,pass42,pass43,pass44,pass45,pass46,pass47,pass48,pass49,pass50,pass51,pass52,pass53,pass54,pass55,pass56,pass57,pass58,pass59,pass60,pass61, Bool.false_or]
end Live

open Live

private def rowPairs : List (Fin 64 × Fin 64) := [(11, 3), (11, 9), (11, 10), (13, 5), (13, 9), (13, 12), (15, 7), (15, 14), (21, 5), (21, 17), (21, 20), (23, 7), (23, 19), (23, 22), (25, 9), (25, 17), (25, 24), (26, 10), (26, 18), (26, 24), (27, 19), (29, 28), (30, 14), (30, 22), (30, 28), (37, 5), (37, 33), (37, 36), (38, 6), (38, 34), (38, 36), (39, 7), (39, 35), (43, 35), (43, 41), (43, 42), (45, 41), (45, 44), (46, 14), (46, 42), (46, 44), (53, 49), (53, 52), (54, 22), (54, 50), (54, 52), (55, 51), (57, 41), (57, 49), (57, 56), (58, 42), (58, 50), (58, 56), (59, 51), (61, 60), (62, 60)]
private def pairAt (k : Fin 56) : Fin 64 × Fin 64 := rowPairs.getD k.val (0,0)

private def Matches (w : ℕ) (v : Table) : Prop := ∀ k : Fin 56,
  w.testBit k.val = v (pairAt k).1 ∧ w.testBit (56+k.val) = v (pairAt k).2

private lemma separatedPairs : ∀ k : Fin 56,
    target (pairAt k).1 ≠ target (pairAt k).2 := by decide

private def wordSign (p : Bool) (w : ℕ) : ℕ := if p then full ^^^ w else w

private lemma bitWordSign (b : Bool) (w i : ℕ) (hi : i < 112) :
    (wordSign b w).testBit i = xor (w.testBit i) b := by
  have hb : full.testBit i = true := (Nat.testBit_two_pow_sub_one 112 i).trans (by simp [hi])
  cases b <;> simp [wordSign, Nat.testBit_xor, hb]

private lemma covBit (s : List ℕ) (i : ℕ) :
    (cov s).testBit i = true ↔ ∃ w ∈ s, (diff w).testBit i = true := by
  have aux (s : List ℕ) (z : ℕ) :
      (s.foldl (fun a x => a ||| diff x) z).testBit i = true ↔
        z.testBit i = true ∨ ∃ w ∈ s, (diff w).testBit i = true := by
    induction s generalizing z with
    | nil => simp
    | cons w ws ih =>
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      grind
  simpa [cov] using aux s 0

private lemma coverage {s : List ℕ} (h : ∀ k : Fin 56, ∃ w ∈ s,
      w.testBit k.val ≠ w.testBit (56 + k.val)) : feasible s = true := by
  unfold feasible
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 56
  · change _ = Nat.testBit (2 ^ 56 - 1) i
    simp only [Nat.testBit_two_pow_sub_one, hi, decide_true]
    apply (covBit s i).mpr
    obtain ⟨w,hw,hne⟩ := h ⟨i,hi⟩
    refine ⟨w,hw,?_⟩
    have hl : low.testBit i = true := (Nat.testBit_two_pow_sub_one 56 i).trans (by simp [hi])
    simpa [diff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hl, Nat.add_comm] using hne
  · change _ = Nat.testBit (2 ^ 56 - 1) i
    simp only [Nat.testBit_two_pow_sub_one, hi, decide_false]
    by_contra hbad
    obtain ⟨w,_,bad⟩ := (covBit s i).mp (Bool.eq_true_of_not_eq_false hbad)
    have hl : low.testBit i = false := (Nat.testBit_two_pow_sub_one 56 i).trans (by simp [hi])
    simp [diff, Nat.testBit_and, hl] at bad

private def rowOfBit (i : Fin 112) : Fin 64 :=
  if h : i.val < 56 then (pairAt ⟨i.val,h⟩).1 else (pairAt ⟨i.val-56,by omega⟩).2
private def pack (v : Table) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 112 => v (rowOfBit i))).toNat

private lemma bitPack (v : Table) (i : ℕ) : (pack v).testBit i =
    if h : i < 112 then v (rowOfBit ⟨i,h⟩) else false := by
  unfold pack
  change (BitVec.ofBoolListLE _).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

private lemma packMatches (v : Table) : Matches (pack v) v := by
  intro k
  have h1 : k.val < 112 := by omega
  have h2 : 56+k.val < 112 := by omega
  have h3 : ¬56+k.val < 56 := by omega
  simp [bitPack, h1, h2, h3, rowOfBit, k.isLt]

private lemma packGate (a b : Table) (p q : Bool) :
    pack (fun r => signed p a r && signed q b r) =
    wordSign p (pack a) &&& wordSign q (pack b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 112
  · simp [bitPack, hi, bitWordSign, signed]
  · have hf : full.testBit i = false := (Nat.testBit_two_pow_sub_one 112 i).trans (by simp [hi])
    cases p <;> cases q <;> simp [bitPack, hi, wordSign, Nat.testBit_xor, hf]

private lemma differingInput : ∀ i : Fin 6, ∃ k : Fin 56, ∀ j : Fin 6,
    primary j (pairAt k).1 ≠ primary j (pairAt k).2 → j = i := by
  decide

private def Bounds (b : ℕ) (P : List Node) : Prop :=
  ∀ i (hi : i < P.length), P[i].1.1 < P[i].2.1 ∧ P[i].2.1 < b+i
private def NetFacts (V : ℕ → Table) : ℕ → List Node → Prop
  | _, [] => True
  | b, g :: gs =>
    V b = (fun r => signed g.1.2 (V g.1.1) r && signed g.2.2 (V g.2.1) r) ∧ NetFacts V (b+1) gs

private lemma tailBounds {b : ℕ} {g : Node} {P : List Node} (valid : Bounds b (g :: P)) :
    g.1.1 < g.2.1 ∧ g.2.1 < b ∧ Bounds (b+1) P := by
  have hh := valid 0 (by simp)
  simp at hh
  refine ⟨hh.1, hh.2, ?_⟩
  intro i hi
  have ht := valid (i+1) (by simp [hi])
  simp only [List.getElem_cons_succ] at ht
  exact ⟨ht.1, by omega⟩

private lemma earlierRead (w : List Table) (g : Node) (i : ℕ) (hi : i < w.length) :
    (netStep w g).getD i zeroTable = w.getD i zeroTable := by
  simp [netStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma readAdded (w : List Table) (g : Node) :
    (netStep w g).getD w.length zeroTable = (fun r => litVal w g.1 r && litVal w g.2 r) := by
  simp [netStep, List.getD_eq_getElem?_getD]

private lemma runFacts (P : List Node) (w : List Table) (valid : Bounds w.length P) :
    (∀ i < w.length, (P.foldl netStep w).getD i zeroTable = w.getD i zeroTable) ∧
    NetFacts (fun i => (P.foldl netStep w).getD i zeroTable) w.length P := by
  induction P generalizing w with
  | nil => exact ⟨fun _ _ => rfl, trivial⟩
  | cons g P ih =>
    obtain ⟨ordered, before, tail⟩ := tailBounds valid
    have hlen : (netStep w g).length = w.length+1 := by simp [netStep]
    obtain ⟨preserved,facts⟩ := ih (netStep w g) (hlen.symm ▸ tail)
    have old (i : ℕ) (hi : i < w.length) :
        (P.foldl netStep (netStep w g)).getD i zeroTable = w.getD i zeroTable :=
      (preserved i (by omega)).trans (earlierRead w g i hi)
    refine ⟨old, ?_, hlen ▸ facts⟩
    simp only [List.foldl_cons, old _ (lt_trans ordered before), old _ before]
    rw [preserved w.length (by omega),readAdded]
    rfl

private def refs (g : Node) : ℕ × ℕ := (g.1.1,g.2.1)

private lemma orderedRefs (P : List Node) (b : ℕ) (hv : Bounds b P) :
    LmetaNeeded.ordered b (P.map refs) := by
  induction P generalizing b with
  | nil => trivial
  | cons g P ih =>
    obtain ⟨hab,hb,tail⟩ := tailBounds hv
    exact ⟨hab.trans hb,hb,hab.ne,ih (b+1) tail⟩

private lemma wireOps (P : List Node) (V : ℕ → Table) (b : ℕ) (h : NetFacts V b P) :
    LmetaSearch.gateWords wordSign (fun i => pack (V i)) b (P.map refs) := by
  induction P generalizing b with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨eq, ht⟩ := h
    exact ⟨⟨g.1.2,g.2.2, (congrArg pack eq).trans (packGate _ _ _ _)⟩, ih (b+1) ht⟩

private lemma wireDeps (P : List Node) (V : ℕ → Table) (b : ℕ) (h : NetFacts V b P)
    (r s : Fin 64) : LmetaNeeded.dependencies (fun i => V i r) (fun i => V i s) b
      (P.map refs) := by
  induction P generalizing b with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨eq, ht⟩ := h
    refine ⟨?_, ih (b+1) ht⟩
    change V g.1.1 r = V g.1.1 s → V g.2.1 r = V g.2.1 s → V b r = V b s
    intro ha hb
    rw [eq]
    simp [signed, ha, hb]

private lemma depsDrop (pairs : List (ℕ × ℕ)) (b j : ℕ) {u v : ℕ → Bool}
    (h : LmetaNeeded.dependencies u v b pairs) :
    LmetaNeeded.dependencies u v (b+j) (pairs.drop j) := by
  induction j generalizing b pairs with
  | zero => simpa using h
  | succ j ih =>
    cases pairs with
    | nil => trivial
    | cons p ps =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ps (b+1) h.2

private lemma boundaryCoverage (P : List Node) (V : ℕ → Table) (b o : ℕ)
    (h : NetFacts V b P) (sep : ∀ k : Fin 56, V o (pairAt k).1 ≠ V o (pairAt k).2) :
    LmetaSearch.covers feasible (fun i => pack (V i)) b o (P.map refs) := by
  intro j hj s perm
  apply coverage
  intro k
  obtain ⟨x,hx,hne⟩ := LmetaNeeded.separates (b+j) o ((P.map refs).drop j)
    (depsDrop _ b j (wireDeps P V b h (pairAt k).1 (pairAt k).2)) (sep k)
  refine ⟨pack (V x), perm.mem_iff.mpr (List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩), ?_⟩
  obtain ⟨bit1,bit2⟩ := packMatches (V x) k
  simpa only [bit1,bit2] using hne

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private lemma initialBoundary (P : List Node) (V : ℕ → Table) (out : ℕ)
    (bounds : Bounds 6 P) (hout : out < 6+P.length) (facts : NetFacts V 6 P)
    (prim : ∀ i : Fin 6, V i = primary i)
    (sep : ∀ k : Fin 56, V out (pairAt k).1 ≠ V out (pairAt k).2) :
    start.Perm ((LmetaNeeded.needed 6 out (P.map refs)).toList.map fun i => pack (V i)) := by
  have all : LmetaNeeded.needed 6 out (P.map refs) = Finset.range 6 := by
    apply LmetaNeeded.all_inputs 6 out _ (orderedRefs P 6 bounds) (by simpa using hout)
    intro i hi
    obtain ⟨k, only⟩ := differingInput ⟨i,hi⟩
    refine ⟨fun j => V j (pairAt k).1, fun j => V j (pairAt k).2,
      wireDeps P V 6 facts _ _,sep k, ?_⟩
    intro x hx diff
    have eq := prim ⟨x,hx⟩
    change V x = _ at eq
    change V x (pairAt k).1 ≠ V x (pairAt k).2 at diff
    rw [eq] at diff
    exact congrArg Fin.val (only ⟨x,hx⟩ diff)
  rw [all]
  let wrap (i : ℕ) : Fin 6 := ⟨i%6,Nat.mod_lt _ (by decide)⟩
  have init : start = (List.range 6).map (fun i => pack (primary (wrap i))) := by decide
  have nums : (List.range 6).Perm (Finset.range 6).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range) (Finset.nodup_toList _)).2
    simp
  rw [init]
  apply (nums.map (fun i => pack (primary (wrap i)))).trans
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro x hx
  have hx' : x < 6 := Finset.mem_range.mp (Finset.mem_toList.mp hx)
  have eq : wrap x = ⟨x,hx'⟩ := Fin.ext (Nat.mod_eq_of_lt hx')
  rw [eq, ← prim ⟨x,hx'⟩]

private lemma networkAccepts (P : List Node) (ordered : ValidNet P) (budget : P.length ≤ 8)
    (out : Lit) (inRange : out.1 < (runNet P).length) (realized : target = litVal (runNet P) out)
    (stepOK : ∀ {left x y : Nat} {s rest : List Nat} {p : List Nat → Bool}
      (nx ny kx ky : Bool), s.Perm (x :: y :: rest) →
      (LmetaSearch.keep kx x ++ LmetaSearch.keep ky y ++ rest).length < left →
      (∀ s', s'.Perm ((wordSign nx x &&& wordSign ny y) ::
        (LmetaSearch.keep kx x ++ LmetaSearch.keep ky y ++ rest)) → p s' = true) →
      step left s p = true) : search 5 8 start = true := by
  let V : ℕ → Table := fun i => (runNet P).getD i zeroTable
  have six : primaryWires.length = 6 := by simp [primaryWires]
  obtain ⟨initial, facts⟩ := runFacts P primaryWires (six.symm ▸ ordered)
  have hFacts : NetFacts V 6 P := six ▸ facts
  have prim (i : Fin 6) : V i = primary i := by
    change (P.foldl netStep primaryWires).getD i.val zeroTable = _
    rw [initial _ (by omega)]
    simp only [primaryWires, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
  have sep (k : Fin 56) : V out.1 (pairAt k).1 ≠ V out.1 (pairAt k).2 := by
    intro eq
    apply separatedPairs k
    rw [realized]
    change xor (V out.1 (pairAt k).1) out.2 = xor (V out.1 (pairAt k).2) out.2
    rw [eq]
  exact LmetaSearch.accept feasible wordSign step search (fun _ _ => rfl)
    (fun _ _ _ => rfl) stepOK (fun i => pack (V i)) 6 out.1 5 8 (P.map refs) start
    (orderedRefs P 6 ordered) (wireOps P V 6 hFacts) (boundaryCoverage P V 6 out.1 hFacts sep)
    (by simpa using budget)
    (initialBoundary P V out.1 ordered (by simpa [lengthRun] using inRange) hFacts prim sep)

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩,
    ⟨.and, [4, 0]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [9, 12]⟩,
    ⟨.or, [1, 0]⟩, ⟨.and, [13, 14]⟩], 15⟩

private lemma witnessMonotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro gate belongs
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp, by decide⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private lemma witnessCorrect : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit (4007717088 * 2 ^ 32 + 4003506176)
      (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide

end PEqualNP.Outside.L_meta_123264

theorem PEqualNP.Outside.L_meta_123264 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4003506176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003506176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hasCircuit
  by_cases enough : 10 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_123264.witness,
      PEqualNP.Outside.L_meta_123264.witnessMonotone, enough,
      PEqualNP.Outside.L_meta_123264.witnessCorrect⟩
  · obtain ⟨C, fanIn, sizeBound, computes⟩ := hasCircuit
    by_cases usesNot : ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
    · obtain ⟨gs, valid, lengthBound, available⟩ :=
        PEqualNP.Outside.L_meta_123264.representCircuit C fanIn usesNot
      have small : gs.length ≤ 8 := by omega
      have output : PEqualNP.Outside.L_meta_123264.Available gs
          PEqualNP.Outside.L_meta_123264.target := by
        have eq : (fun r => C.eval (List.ofFn fun i =>
            PEqualNP.Outside.L_meta_123264.primary i r)) = PEqualNP.Outside.L_meta_123264.target := by
          funext r
          rw [computes]
          exact congrArg _ (PEqualNP.Outside.L_meta_123264.rowIndex r)
        exact eq ▸ available
      obtain ⟨P, ordered, len, encoded⟩ := PEqualNP.Outside.L_meta_123264.regularize gs valid
      have budget : P.length ≤ 8 := len.trans small
      rcases encoded _ output with ⟨b, constant⟩ | ⟨out, inRange, realized⟩
      · have nonconstant : ∀ b : Bool, PEqualNP.Outside.L_meta_123264.target ≠
            (fun _ => b) := by decide
        exact (nonconstant b constant).elim
      · have accepts := PEqualNP.Outside.L_meta_123264.networkAccepts P ordered budget out inRange
          realized (@PEqualNP.Outside.L_meta_123264.Live.step_accepts)
        exact (Bool.noConfusion (accepts.symm.trans PEqualNP.Outside.L_meta_123264.Live.replay))
    · refine ⟨C, ?_, sizeBound, computes⟩
      intro g hg
      obtain ⟨op, lengthBound⟩ := fanIn g hg
      refine ⟨?_, lengthBound⟩
      rcases op with hand | hor | hnot
      · exact Or.inl hand
      · exact Or.inr hor
      · exact (usesNot ⟨g, hg, hnot⟩).elim
