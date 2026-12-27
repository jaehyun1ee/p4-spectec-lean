//! Declaration order for Lean: strongly connected components, dependencies first
//!
//! Lean reads declarations in order and wants mutually recursive ones
//! in a single `mutual` block.
//! `sccs` groups the nodes of a dependency graph into such blocks,
//! each after the blocks it refers to;
//! `typ_refs` lists the types a specification type mentions.

use crate::lang::{al::ast::*, traits::print::Print};

/// Groups nodes into strongly connected components, dependencies first.
///
/// `edges[node]` lists the nodes that `node` refers to.
/// Components keep source order where the dependencies allow.
pub fn sccs(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let count = edges.len();
    let mut indices = vec![UNSEEN; count];
    let mut lows = vec![0; count];
    let mut is_stacked = vec![false; count];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut index_next = 0;
    for root in 0..count {
        if indices[root] != UNSEEN {
            continue;
        }
        // Tarjan's algorithm with an explicit stack of (node, next edge)
        let mut frames = vec![(root, 0)];
        indices[root] = index_next;
        lows[root] = index_next;
        index_next += 1;
        stack.push(root);
        is_stacked[root] = true;
        while let Some((node, idx_edge)) = frames.last_mut() {
            let node = *node;
            if let Some(&node_next) = edges[node].get(*idx_edge) {
                *idx_edge += 1;
                // Descend into an unseen node, or note a back edge
                if indices[node_next] == UNSEEN {
                    indices[node_next] = index_next;
                    lows[node_next] = index_next;
                    index_next += 1;
                    stack.push(node_next);
                    is_stacked[node_next] = true;
                    frames.push((node_next, 0));
                } else if is_stacked[node_next] {
                    lows[node] = lows[node].min(indices[node_next]);
                }
                continue;
            }
            // The node is done: close its component if it is a root
            frames.pop();
            if let Some((node_parent, _)) = frames.last() {
                lows[*node_parent] = lows[*node_parent].min(lows[node]);
            }
            if lows[node] == indices[node] {
                let mut component = Vec::new();
                loop {
                    let node_member = stack.pop().expect("the root is on the stack");
                    is_stacked[node_member] = false;
                    component.push(node_member);
                    if node_member == node {
                        break;
                    }
                }
                component.sort_unstable();
                components.push(component);
            }
        }
    }
    components
}

/// Collects the printed names of the types a type mentions.
pub fn typ_refs(typ: &TypKind, refs: &mut Vec<String>) {
    match typ {
        TypKind::Bool | TypKind::Num(_) | TypKind::Text => {}
        TypKind::Var(name, targs) => {
            refs.push(Print::to_string(name));
            targs.iter().for_each(|targ| typ_refs(&targ.node, refs));
        }
        TypKind::Tuple(typs) => typs.iter().for_each(|typ| typ_refs(&typ.node, refs)),
        TypKind::Iter(typ_inner, _) => typ_refs(&typ_inner.node, refs),
        TypKind::Func(func_typ) => {
            func_typ
                .typs_params
                .iter()
                .for_each(|typ| typ_refs(&typ.node, refs));
            typ_refs(&func_typ.typ_ret.node, refs);
        }
    }
}
